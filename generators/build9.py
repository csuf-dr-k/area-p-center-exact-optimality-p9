"""Build the P9Cert modules with at most N concurrent `lake build <module>:olean` processes (2026-12-05; own code adapted from Research/AttainmentP8/generators/build_cert.py, niceness 19 per the process-priority policy).

A module is started only when every module it imports has been built successfully, so concurrent Lake processes
never build the same module.  Each build's output goes to LOGDIR/<module>.log; a build counts as successful only
with exit status 0 and no line matching the warning/error pattern of verify.sh.  After a failure no new builds are
started (running ones finish).  Status (per-module seconds and result) is kept in LOGDIR/status.json, so a rerun
skips modules already built successfully.

usage: python3 -I build_cert.py PLAN.json LOGDIR [N=8] [--only M,M,...]
"""
import sys, os, json, re, time, subprocess
os.nice(max(0, 19 - os.nice(0)))      # lowest CPU priority (process-priority policy); children inherit it
plan_f, logdir = sys.argv[1], sys.argv[2]
N = int(sys.argv[3]) if len(sys.argv) > 3 and not sys.argv[3].startswith('--') else 8
only = None
if '--only' in sys.argv: only = set(sys.argv[sys.argv.index('--only') + 1].split(','))
ROOT = '/home/pkalczynski/lean-proofs/MathResearch'
os.makedirs(logdir, exist_ok=True)
plan = json.load(open(plan_f))
mods = {m['name']: m for m in plan['modules']}
if only: mods = {k: v for k, v in mods.items() if k in only}
stf = os.path.join(logdir, 'status.json')
status = json.load(open(stf)) if os.path.exists(stf) else {}
done = {k for k, v in status.items() if v.get('ok')}
if 'P9Cert.Base' not in mods: done.add('P9Cert.Base')   # built separately (stage 1)
WARN = re.compile(r'(^|\s)(warning|error):')
env = dict(os.environ); env['PATH'] = os.path.expanduser('~/.elan/bin') + ':' + env['PATH']


def depth(name, memo={}):
    if name in memo: return memo[name]
    m = mods.get(name)
    memo[name] = 0 if m is None else m['est'] + max([0] + [depth(i) for i in m['imports'] if i in mods])
    return memo[name]


def downstream(name, memo={}):
    """estimated seconds of everything that waits for `name` (critical-path priority)"""
    if name in memo: return memo[name]
    users = [k for k, m in mods.items() if name in m['imports']]
    memo[name] = mods[name]['est'] + max([0] + [downstream(u) for u in users])
    return memo[name]


running = {}; failed = []
t0 = time.time()
todo = [k for k in mods if k not in done]
print('modules to build', len(todo), 'already built', len(done & set(mods)), flush=True)
while True:
    # collect finished
    for name, (p, ts, lf) in list(running.items()):
        if p.poll() is None: continue
        del running[name]
        out = open(lf).read()
        bad = [l for l in out.splitlines() if WARN.search(l)]
        ok = p.returncode == 0 and not bad
        status[name] = {'ok': ok, 'seconds': round(time.time() - ts, 1), 'exit': p.returncode, 'issues': bad[:5]}
        json.dump(status, open(stf, 'w'), indent=1)
        print('%s %s %.0fs%s' % ('OK  ' if ok else 'FAIL', name, time.time() - ts, '' if ok else ' ' + repr(bad[:2])), flush=True)
        if ok: done.add(name)
        else: failed.append(name)
    if failed and not running: break
    left = [k for k in mods if k not in done and k not in running and k not in failed]
    if not left and not running: break
    if not failed:
        ready = [k for k in left if all(i in done for i in mods[k]['imports'])]
        ready.sort(key=lambda k: -downstream(k))
        while ready and len(running) < N:
            k = ready.pop(0)
            lf = os.path.join(logdir, k + '.log')
            p = subprocess.Popen(['nice', '-n', '19', 'lake', 'build', k + ':olean'], cwd=ROOT, env=env,
                                 stdout=open(lf, 'w'), stderr=subprocess.STDOUT)
            running[k] = (p, time.time(), lf)
    time.sleep(5)
tot = time.time() - t0
print('finished: built %d, failed %s, wall %.0fs' % (len([k for k in mods if k in done]), failed, tot), flush=True)
sys.exit(1 if failed else 0)
