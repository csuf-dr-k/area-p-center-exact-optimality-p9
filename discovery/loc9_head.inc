// loc9.cpp -- discovery tool (NOT part of any proof; floating point, untrusted).
// Localization branch-and-bound for the p=9 square covering at squared threshold T, with all nine
// facilities labeled by the nine anchors (a = 3i+j, anchor (i/2, j/2)).  Node test, in order:
//   (1) anchor contraction + fixed-witness exclusion + single-coverer contraction (rounds);
//   (2) stress acceptance 'A': moving-contact topology of one of the 8 D4 images holds on the box
//       (then the stress identity gives s^2 >= t*; heuristic float bounds here);
//   (3) linear Lagrangian moving-witness leaf 'G' (affine witnesses, LP multipliers) as in loc8.cpp.
// Generic pieces (dense simplex, 2nd-order AD) are copied verbatim from AttainmentP8/discovery/loc8.cpp.
// build: g++ -O2 -march=native -std=c++17 -pthread -o loc9 loc9.cpp
// usage: ./loc9 run CONSTS nthreads depth cap tlim [opts]  |  ./loc9 stest CONSTS
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstring>
#include <vector>
#include <array>
#include <map>
#include <string>
#include <algorithm>
#include <thread>
#include <atomic>
#include <mutex>
#include <chrono>
#include <fstream>
#include <sstream>
#include <random>
using namespace std;
static const int P = 9, N = 18;
typedef array<double, N> Vec;
