// Necessary tests for a binary tensor to have rank at most 16.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error Assertions must be enabled
#endif
using namespace std;
using U = uint64_t;
using B = unsigned char;
struct Set {
  U w[4] = {};
  void add(int i) { w[i / 64] |= 1ull << (i % 64); }
  void del(int i) { w[i / 64] &= ~(1ull << (i % 64)); }
  bool has(int i) const { return (w[i / 64] >> (i % 64)) & 1; }
  int size() const {
    int n = 0;
    for (U a : w)
      n += __builtin_popcountll(a);
    return n;
  }
  bool any() const { return w[0] | w[1] | w[2] | w[3]; }
  int pop() {
    for (int i = 0; i < 4; i++)
      if (w[i]) {
        int j = __builtin_ctzll(w[i]);
        w[i] &= w[i] - 1;
        return i * 64 + j;
      }
    return 0;
  }
  Set operator&(Set b) const {
    for (int i = 0; i < 4; i++)
      b.w[i] &= w[i];
    return b;
  }
  Set operator|(Set b) const {
    for (int i = 0; i < 4; i++)
      b.w[i] |= w[i];
    return b;
  }
  Set minus(Set b) const {
    for (int i = 0; i < 4; i++)
      b.w[i] = w[i] & ~b.w[i];
    return b;
  }
};
int dot(int a, int b) { return __builtin_parity(a & b); }
int rank8(U p) {
  int r = 0;
  while (p) {
    int i = __builtin_ctzll(p);
    U row = (p >> (i & 56)) & 255;
    p ^= ((p >> (i & 7)) & 0x0101010101010101ull) * row;
    ++r;
  }
  return r;
}
Set all, active[256];
U mat[512], outer[256][256];
int ranks[512], ix[256], pt[16], ex[16], act[16];
Set good[512][2][256], domain[512];
long long profiles;
// Each x has just two possible slice matrices. Bit 8 selects the rank-one
// update. good[x][j][b] lists c passing removal with slack j.
void init() {
  for (int b = 1; b < 256; b++) {
    all.add(b);
    for (int c = 1; c < 256; c++) {
      if (dot(b, c))
        active[b].add(c);
      for (int i = 0; i < 8; i++)
        if (b >> i & 1)
          outer[b][c] |= U(c) << (8 * i);
    }
  }
  U base[8] = {};
  int v;
  for (auto &s : base)
    for (int i = 0; i < 64; i++) {
      cin >> v;
      s |= U(v & 1) << i;
    }
  assert(cin);
  for (int x = 1; x < 512; x++)
    if (x != 256) {
      U m = x & 256 ? outer[2][11] : 0;
      for (int i = 0; i < 8; i++)
        if (x >> i & 1)
          m ^= base[i];
      mat[x] = m;
      int r = ranks[x] = rank8(m);
      assert(r);
      for (int b = 1; b < 256; b++)
        for (int c = 1; c < 256; c++) {
          int l = rank8(m ^ outer[b][c]);
          if (l < r) {
            domain[x].add(b);
            good[x][0][b].add(c);
          }
          if (l <= r)
            good[x][1][b].add(c);
        }
    }
  for (int a = 1; a < 16; a++)
    for (int i = 1; i < 16; i++)
      if (dot(a, i))
        act[a] |= 1 << i;
}
int testpts[16];
int tight, mid;
// Tight points force b into the column space and rule out zero padding.
bool removable(int a) {
  int z = act[a] & tight;
  if (!z)
    return true;
  Set d = all;
  int n = 0;
  for (; z; z &= z - 1) {
    int x = pt[__builtin_ctz(z)];
    d = d & domain[x];
    testpts[n++] = x;
  }
  if (!d.any())
    return false;
  int k = n;
  for (int y = act[a] & mid; y; y &= y - 1)
    testpts[k++] = pt[__builtin_ctz(y)];
  while (int b = d.pop()) {
    Set h = good[testpts[0]][0][b];
    for (int i = 1; i < n && h.any(); i++)
      h = h & good[testpts[i]][0][b];
    for (int i = n; i < k && h.any(); i++)
      h = h & good[testpts[i]][1][b];
    if (h.any())
      return true;
  }
  return false;
}
// Use the Walsh transform to recover restricted multiplicities.
bool inspect() {
  int v[16] = {};
  tight = mid = 0;
  for (int i = 1; i < 16; i++) {
    v[i] = ranks[pt[i]] + ex[i];
    if (!ex[i])
      tight |= 1 << i;
    if (ex[i] == 1)
      mid |= 1 << i;
  }
  for (int s = 1; s < 16; s *= 2)
    for (int i = 0; i < 16; i++)
      if (!(i & s)) {
        int a = v[i], b = v[i + s];
        v[i] = a + b;
        v[i + s] = a - b;
      }
  assert(v[0] % 8 == 0);
  for (int i = 1; i < 16; i++)
    if (v[i] > 0 || v[i] % 8)
      return false;
  ++profiles;
  int best = 0, h = 0;
  for (int i = 1; i < 16; i++)
    if (v[i]) {
      int j = __builtin_popcount(act[i] & tight);
      if (j > h)
        best = i, h = j;
    }
  if (best && !removable(best))
    return false;
  for (int i = 1; i < 16; i++)
    if (v[i] && i != best && !removable(i))
      return false;
  return true;
}
// Enumerate the increments in sorted order. Their XOR is forced mod 4.
bool dist(int start, int slack, int target) {
  assert(slack >= 0 && slack % 2 == 0);
  if (!slack)
    return inspect();
  if (slack == 2) {
    if (target < start)
      return false;
    ex[target] += 2;
    bool ok = inspect();
    ex[target] -= 2;
    return ok;
  }
  for (int i = start; i < 16; i++) {
    ex[i] += 2;
    bool ok = dist(i, slack - 2, target ^ i);
    ex[i] -= 2;
    if (ok)
      return true;
  }
  return false;
}
int threshold = 84;
// At most m visible terms. Accept large slack without drawing any conclusion.
bool check(int m) {
  int sum = 0;
  for (int i = 1; i < 16; i++)
    sum += ranks[pt[i]];
  if (sum < threshold - 8 * (12 - m))
    return true;
  if (sum > 8 * m)
    return false;
  for (int p = 0; p < 16; p++) {
    int slack = 8 * m - sum;
    for (int i = 1; i < 16; i++) {
      ex[i] = (ranks[pt[i]] + dot(i, p)) % 2;
      slack -= ex[i];
    }
    if (slack < 0)
      continue;
    int target = 0;
    for (int a = 1; a < 16; a *= 2) {
      int u = 0;
      for (int i = 1; i < 16; i++)
        if (i & a)
          u += ranks[pt[i]] + ex[i];
      if (u & 2)
        target |= a;
    }
    if (dist(1, slack, target))
      return true;
  }
  return false;
}
// The cache key is the restriction of the shift to this four-space.
struct Space {
  int ws[15];
  B x[16], dual[15];
  int8_t cache[16];
};
vector<Space> spaces;
void readspaces() {
  int u;
  while (cin >> u && u) {
    Space h = {};
    for (int i = 1; i < 16; i *= 2) {
      int v;
      cin >> v;
      h.x[i] = v;
    }
    for (int i = 1; i < 16; i++)
      if (i & (i - 1))
        h.x[i] = h.x[i & (i - 1)] ^ h.x[i & -i];
    int m = 0;
    for (int i = 1; i < 256; i++)
      if (!dot(i, h.x[1]) && !dot(i, h.x[2]) && !dot(i, h.x[4]) &&
          !dot(i, h.x[8]))
        h.dual[m++] = i;
    assert(m == 15);
    spaces.push_back(h);
  }
  assert(cin && spaces.size() == 200787);
}

Set E[98000], S3[98000];
int index3[2800000], num;
int key(int a, int b, int c) {
  return a + b * (b - 1) / 2 + c * (c - 1) * (c - 2) / 6;
}
int id(int a, int b, int c) { return index3[key(a, b, c)]; }
// Index every three-space by any independent triple. Store the 15 three-spaces
// inside each dual four-space.
void prep() {
  for (int c = 1; c < 256; c++)
    for (int b = 1; b < c; b++)
      for (int a = 1; a < b; a++)
        if ((a ^ b) != c && !id(a, b, c)) {
          ++num;
          int x[7] = {a, b, c, a ^ b, a ^ c, b ^ c, a ^ b ^ c};
          sort(x, x + 7);
          for (int i = 0; i < 7; i++) {
            S3[num].add(x[i]);
            for (int j = 0; j < i; j++)
              for (int k = 0; k < j; k++)
                if ((x[k] ^ x[j]) != x[i])
                  index3[key(x[k], x[j], x[i])] = num;
          }
        }
  assert(num == 97155);
  for (auto &h : spaces) {
    int n = 0;
    for (int i = 0; i < 15; i++)
      for (int j = 0; j < i; j++)
        for (int k = 0; k < j; k++) {
          int v = id(h.dual[k], h.dual[j], h.dual[i]);
          if (!v)
            continue;
          Set b = S3[v];
          if (b.pop() == h.dual[k] && b.pop() == h.dual[j]) {
            b.del(h.dual[k] ^ h.dual[j]);
            if (b.pop() == h.dual[i])
              h.ws[n++] = v;
          }
        }
    assert(n == 15);
    sort(h.ws, h.ws + 15);
    assert(adjacent_find(h.ws, h.ws + 15) == h.ws + 15);
  }
}
long long nodes[18], passed, large, covered;
int basis[16], shift;
vector<int> choices[16];
int order[16], chosen[16], remain[256];
U slice[256];
long long solutions;
// Subtract one full product at a time. Check the remaining rank budget on every
// slice.
void solve(int n) {
  if (n == 16) {
    for (int i = 1; i < 256; i++)
      assert(slice[i] == 0 && remain[i] == 0);
    solutions++;
    cout << "solution " << shift;
    for (int i = 0; i < 16; i++)
      cout << " " << basis[i] << "," << (chosen[i] >> 8) << ","
           << (chosen[i] & 255);
    cout << endl;
    return;
  }
  int i = order[n];
  for (int bc : choices[i]) {
    U m = outer[bc >> 8][bc & 255];
    bool ok = true;
    for (int x = 1; x < 256; x++)
      if (dot(x, basis[i]) && rank8(slice[x] ^ m) >= remain[x]) {
        ok = false;
        break;
      }
    if (!ok)
      continue;
    chosen[i] = bc;
    for (int x = 1; x < 256; x++)
      if (dot(x, basis[i])) {
        slice[x] ^= m;
        remain[x]--;
      }
    solve(n + 1);
    for (int x = 1; x < 256; x++)
      if (dot(x, basis[i])) {
        slice[x] ^= m;
        remain[x]++;
      }
  }
}
// All first masks are known. Enumerate individual complementary pairs.
bool feasible(const Set &used) {
  int w[256];
  for (int x = 1; x < 256; x++) {
    w[x] = (used & active[x]).size() - ranks[ix[x]];
    if (w[x] < 0)
      return false;
  }
  covered++;
  for (int j = 0; j < 16; j++) {
    int a = basis[j];
    choices[j].clear();
    order[j] = j;
    Set d = all;
    int xs[128], n = 0;
    for (int x = 1; x < 256; x++)
      if (dot(x, a) && w[x] == 0) {
        d = d & domain[ix[x]];
        xs[n++] = x;
      }
    if (!d.any())
      return false;
    int tight_count = n;
    for (int x = 1; x < 256; x++)
      if (dot(x, a) && w[x] == 1)
        xs[n++] = x;
    bool ok = false;
    while (int b = d.pop()) {
      Set c = all;
      for (int i = 0; i < n && c.any(); i++)
        c = c & good[ix[xs[i]]][i >= tight_count][b];
      while (int y = c.pop()) {
        ok = true;
        choices[j].push_back(256 * b + y);
      }
    }
    if (!ok)
      return false;
  }
  for (int x = 1; x < 256; x++) {
    slice[x] = mat[ix[x]];
    remain[x] = w[x] + ranks[ix[x]];
  }
  sort(order, order + 16,
       [](int i, int j) { return choices[i].size() < choices[j].size(); });

  solve(0);
  return true;
}
int label[256], ord[256], freq[256];
int counts[98000];
unsigned short avail[98000][256];
Set edge[256][256], pairs[256][256], hi[98000];
int limit[98000];

int triple(int a, int b, int c) {
  if (a > b)
    swap(a, b);
  if (b > c)
    swap(b, c);
  if (a > b)
    swap(a, b);
  return id(a, b, c);
}
// For a doubled mask a, search the quotient by a for 14 further factors.
bool clique(int n, Set opts, int a) {
  if (n == 14) {
    for (int x = 1; x < 256; x++)
      if (!dot(x, a)) {
        int cnt = 0;
        for (int i = 0; i < n; i++)
          cnt += dot(x, basis[i]);
        if (cnt < ranks[ix[x]])
          return false;
      }
    return true;
  }
  while (int b = opts.pop()) {
    if (opts.size() < 13 - n)
      break;
    Set next = opts & edge[a][b];
    if (next.size() < 13 - n)
      continue;
    for (Set z = next; z.any();) {
      int c = z.pop();
      for (int i = 0; i < n; i++) {
        int j = triple(a, b, basis[i]);
        if (!S3[j].has(c) && !hi[j].has(ord[c])) {
          next.del(c);
          break;
        }
      }
    }
    basis[n] = b;
    if (next.size() >= 13 - n && clique(n + 1, next, a))
      return true;
  }
  return false;
}
// edge[a][b] is the union of three-spaces through a,b that allow four
// occurrences.
bool testrep() {
  memset(edge, 0, sizeof(edge));
  for (int i = 1; i <= num; i++)
    if (limit[i] >= 4) {
      Set s = S3[i];
      for (Set z = s; z.any();) {
        int a = z.pop();
        for (Set v = s; v.any();) {
          int b = v.pop();
          if (b != a)
            edge[a][b] = edge[a][b] | s;
        }
      }
    }
  for (int a = 1; a < 256; a++) {
    Set possible;
    for (int b = 1; b < 256; b++)
      if (b < (a ^ b)) {
        if (edge[a][b].size() == 255) {
          cerr << "pair " << a << "," << b << endl;
          return true;
        }
        if (edge[a][b].size() >= 29)
          possible.add(b);
      }
    if (possible.size() >= 14 && clique(0, possible, a)) {
      cerr << "clique " << a << endl;
      return true;
    }
  }
  return false;
}
// Enumerate sets of 16 distinct masks, ordered by frequency. Only opts and the
// precomputed extension sets use order indices.
void enumerateSets(int n, Set opts, Set used) {
  ++nodes[n];
  if (n == 16) {
    large++;
    if (!feasible(used))
      return;
    passed++;
    return;
  }
  while (int bit = opts.pop()) {
    if (opts.size() < 15 - n)
      break;
    int x = label[bit];
    Set next = opts;
    int a, b, c;
    for (int i = 0; i < n; i++) {
      next = next & pairs[basis[i]][x];
      if (next.size() < 15 - n)
        goto skip;
    }
    for (int i = n - 1; i >= 1; i--)
      for (int j = i - 1; j >= 0; j--) {
        a = basis[j];
        b = basis[i];
        c = x;
        if (a > b)
          swap(a, b);
        if (b > c)
          swap(b, c);
        if (a > b)
          swap(a, b);
        if ((a ^ b) == c)
          continue;
        if (!E[id(a, b, c)].any())
          goto skip;
        auto &e = E[id(a, b, c)];
        next = next & e;
        if (limit[id(a, b, c)] < 4) {
          next.del(ord[a ^ b ^ c]);
          next.del(ord[a ^ b]);
          next.del(ord[b ^ c]);
          next.del(ord[a ^ c]);
        }
        if (next.size() < 15 - n)
          goto skip;
      }
    basis[n] = x;
    {
      Set more = used;
      more.add(x);
      enumerateSets(n + 1, next, more);
    }
  skip:;
  }
}
// For W of dimension three, counts is the sum of capacities above three.
// avail subtracts cosets invisible to the slice. E and hi require four and five
// occupants respectively.
void run(int t) {
  shift = t;
  solutions = profiles = passed = large = covered = 0;
  memset(nodes, 0, sizeof(nodes));
  memset(freq, 0, sizeof(freq));
  memset(pairs, 0, sizeof(pairs));
  memset(hi, 0, sizeof(hi));
  memset(E, 0, sizeof(E));
  memset(counts, 0, sizeof(counts));
  memset(avail, 0, sizeof(avail));
  for (int i = 1; i < 256; i++)
    ix[i] = i + 256 * dot(i, t);
  int kept = 0;
  vector<Space *> accepted;
  for (auto &h : spaces) {
    int p = 0;
    for (int i = 1; i < 16; i *= 2)
      if (dot(h.x[i], t))
        p |= i;
    if (!h.cache[p]) {
      for (int i = 1; i < 16; i++)
        pt[i] = ix[h.x[i]];
      int m = 12;
      while (m >= 1 && check(m))
        m--;
      h.cache[p] = 12 - m;
      if (m == 12)
        h.cache[p] = -1;
    }
    if (h.cache[p] < 0)
      continue;
    ++kept;
    accepted.push_back(&h);
    for (int a : h.dual)
      freq[a]++;
    int cap = h.cache[p];
    for (int v : h.ws) {
      counts[v] += cap;
      for (int j = 1; j < 16; j++)
        avail[v][h.x[j]] += cap;
    }
  }
  for (int i = 1; i < 256; i++)
    label[i] = i;
  sort(label + 1, label + 256, [](int a, int b) {
    return freq[a] == freq[b] ? a < b : freq[a] < freq[b];
  });
  for (int i = 1; i < 256; i++)
    ord[label[i]] = i;
  for (auto p : accepted) {
    auto &h = *p;
    Set S;
    for (int a : h.dual)
      S.add(ord[a]);

    int q = 0;
    for (int i = 1; i < 16; i *= 2)
      if (dot(h.x[i], t))
        q |= i;
    for (int v : h.ws) {
      E[v] = E[v] | S;
      if (h.cache[q] >= 2)
        hi[v] = hi[v] | S;
    }
  }
  int ngood = 0;
  for (int v = 1; v <= num; v++) {
    limit[v] = 2;
    for (int m = 3; m <= 4; m++) {
      if (m == 4 && E[v].size() != 255)
        break;
      bool ok = counts[v] - 31 * (m - 3) >= 16 - m;
      for (int x = 1; x < 256 && ok; x++)
        if (counts[v] - avail[v][x] - 16 * (m - 3) < ranks[ix[x]] &&
            !(S3[v] & active[x]).any())
          ok = false;
      if (!ok)
        break;
      limit[v] = m;
    }
    if (limit[v] < 3) {
      E[v] = Set{};
      continue;
    }
    ngood++;
    Set s = S3[v], os;
    for (Set z = s; z.any();) {
      int a = z.pop();
      os.add(ord[a]);
    }
    for (Set z = s; z.any();) {
      int a = z.pop();
      for (Set y = s; y.any();) {
        int b = y.pop();
        if (a != b)
          pairs[a][b] = pairs[a][b] | os;
      }
    }
  }
  for (int a = 1; a < 256; a++)
    for (int b = 1; b < 256; b++)
      if (pairs[a][b].size() != 255)
        pairs[a][b].del(ord[a ^ b]);

  if (testrep()) {
    cerr << "Unresolved repetition for " << t << endl;
    exit(2);
  }
  enumerateSets(0, all, Set{});
  cout << "case " << t << " " << kept << " " << ngood << " " << large << " "
       << covered << " " << passed << " " << solutions << endl;
}
int main(int argc, char **argv) {
  assert(argc == 2);
  threshold = atoi(argv[1]);
  assert(threshold >= 80 && threshold <= 90);
  init();
  readspaces();
  prep();
  cout << "# mask four_spaces three_spaces sets slice_pass removal_pass "
          "solutions"
       << endl;
  for (int i = 1; i <= 255; i++)
    run(i);
  cout << "complete" << endl;
}
