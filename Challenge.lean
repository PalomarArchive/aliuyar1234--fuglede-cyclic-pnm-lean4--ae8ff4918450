module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.LinearAlgebra.Matrix.SemiringInverse
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Nat.Squarefree

@[expose] public section

/-!
# Fuglede's conjecture for two families of cyclic orders

The finite cyclic question asks, for each positive N, whether every nonempty
subset of ℤ/Nℤ has an orthogonal basis of characters exactly when translates
partition the group. Frequencies use the usual self-duality of ℤ/Nℤ. For a set
of size k, k pairwise orthogonal character restrictions form a basis because
each has squared norm k. The definitions below spell out this test.

## Scope and comparison

Somlai [arXiv:2607.26534](https://arxiv.org/abs/2607.26534) obtained the
tile-to-spectral implication at square-free orders and the converse for
rapidly growing prime factors. By October 2026 Tan and Zhang
[arXiv:2610.02218](https://arxiv.org/abs/2610.02218) had proved both directions
at every square-free order. Their elimination of an unused odd prime motivates
the projection argument here. A allows an arbitrary exponent on one prime.
B replaces square-freeness by a size hypothesis and preserves both members
of a spectral pair under reduction.

In November 2026 Song and Wang [arXiv:2611.38476](https://arxiv.org/abs/2611.38476)
reported the equivalence for orders pⁿqᵃ. C allows an additional square-free
cofactor m. Its spectral-to-tile proof uses explicit inequalities even when
m = 1. Its tile-to-spectral proof needs neither inequality. The common
complements in A, B and C depend only on the spectrum and the fixed parameters.

These statements leave out the general converse with two repeated primes and
an arbitrary coprime square-free cofactor, general orders pⁿqᵃrᵇ with three
repeated primes, and the question on the real line. All claims below concern
finite groups. See [Uyar, Theorems A–C](https://doi.org/10.5281/zenodo.25109611).
-/

noncomputable section
namespace FugledeCyclic

/-- The character with frequency y evaluated at x, using the least residue of xy. -/
def charPair (N : ℕ) (x y : ZMod N) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((x * y).val : ℂ) / (N : ℂ))

/-- B indexes an orthogonal basis on A. The sum is the inner product of two columns. -/
def IsSpectralPair (N : ℕ) [NeZero N] (A B : Finset (ZMod N)) : Prop :=
  A.Nonempty ∧ A.card = B.card ∧
  ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → ∑ a ∈ A, charPair N a (b₁ - b₂) = 0

/-- A admits a spectrum B. -/
def IsSpectral (N : ℕ) [NeZero N] (A : Finset (ZMod N)) : Prop :=
  ∃ B, IsSpectralPair N A B

/-- Every group element has exactly one representation a + d with a in A and d in D. -/
def TilesWith (N : ℕ) (A D : Finset (ZMod N)) : Prop :=
  A.Nonempty ∧ D.Nonempty ∧
  ∀ g : ZMod N, ∃! z : ZMod N × ZMod N, z.1 ∈ A ∧ z.2 ∈ D ∧ z.1 + z.2 = g

/-- Some translation set D gives a partition by translates of A. -/
def Tiles (N : ℕ) (A : Finset (ZMod N)) : Prop := ∃ D, TilesWith N A D

/-- Finite cyclic Fuglede equivalence at order N, for all nonempty subsets. -/
def FugledeHolds (N : ℕ) [NeZero N] : Prop :=
  ∀ A : Finset (ZMod N), A.Nonempty → (IsSpectral N A ↔ Tiles N A)

open scoped Classical in
/-- Exponents j from 1 to n where the character sum over B vanishes at frequency N / pʲ. -/
def pureZeroLevels (N p n : ℕ) (B : Finset (ZMod N)) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun j => ∑ b ∈ B, charPair N b (↑(N / p ^ j)) = 0

/-- Residues below pⁿ with the digit in position n − j fixed to zero for each j in J. -/
def digitSet (p n : ℕ) (J : Finset ℕ) : Finset ℕ :=
  (Finset.range (p ^ n)).filter fun z =>
    ∀ j ∈ J, z / p ^ (n - j) % p = 0

/-- Use the p-digit test and require divisibility by s. The t-coordinate is free. -/
def commonComplementB (p n s t : ℕ) [NeZero (p ^ n * s * t)]
    (B : Finset (ZMod (p ^ n * s * t))) : Finset (ZMod (p ^ n * s * t)) :=
  Finset.univ.filter fun z =>
    z.val % p ^ n ∈ digitSet p n (pureZeroLevels (p ^ n * s * t) p n B) ∧ s ∣ z.val

/-- Use the p-digit test and require divisibility by gcd(|B|, m). -/
def commonComplementA (p n m : ℕ) [NeZero (p ^ n * m)]
    (B : Finset (ZMod (p ^ n * m))) : Finset (ZMod (p ^ n * m)) :=
  Finset.univ.filter fun z =>
    z.val % p ^ n ∈ digitSet p n (pureZeroLevels (p ^ n * m) p n B) ∧
    Nat.gcd B.card m ∣ z.val

/-- Impose both prime-digit tests and divisibility by gcd(|B|, m). -/
def commonComplementC (p n q a m : ℕ) [NeZero (p ^ n * q ^ a * m)]
    (B : Finset (ZMod (p ^ n * q ^ a * m))) : Finset (ZMod (p ^ n * q ^ a * m)) :=
  Finset.univ.filter fun z =>
    z.val % p ^ n ∈ digitSet p n (pureZeroLevels (p ^ n * q ^ a * m) p n B) ∧
    z.val % q ^ a ∈ digitSet q a (pureZeroLevels (p ^ n * q ^ a * m) q a B) ∧
    Nat.gcd B.card m ∣ z.val

namespace Results

-- Only this independent statement module has deliberate Comparator placeholders.
-- Keep proof warnings enabled throughout the separate Solution build.
set_option warn.sorry false

/-- Theorem A. One prime may occur to arbitrary multiplicity in the group order. -/
theorem theoremA {p n m : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hm : Squarefree m)
    (hcop : p.Coprime m) [NeZero (p ^ n * m)] :
    FugledeHolds (p ^ n * m) := by
  sorry

/-- A spectral set in Theorem A has size dividing the order. -/
theorem theoremA_size_dvd {p n m : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hm : Squarefree m)
    (hcop : p.Coprime m) [NeZero (p ^ n * m)]
    (A : Finset (ZMod (p ^ n * m))) (h : IsSpectral (p ^ n * m) A) :
    A.card ∣ p ^ n * m := by
  sorry

/-- The same translations work for every A sharing spectrum B in Theorem A. -/
theorem theoremA_common_complement {p n m : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hm : Squarefree m)
    (hcop : p.Coprime m) [NeZero (p ^ n * m)]
    (B A : Finset (ZMod (p ^ n * m))) (h : IsSpectralPair (p ^ n * m) A B) :
    TilesWith (p ^ n * m) A (commonComplementA p n m B) := by
  sorry

/-- Theorem B. At size pᵛs it suffices that the largest power of two dividing t is less than p.
The factors s and t need not be square-free. -/
theorem theoremB {p n s t v : ℕ} (hp : p.Prime) (hv : v ≤ n) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hst : s.Coprime t) (hm : p.Coprime (s * t)) (hlt : 2 ^ padicValNat 2 t < p)
    [NeZero (p ^ n * s * t)] (A : Finset (ZMod (p ^ n * s * t)))
    (ha : A.Nonempty) (hk : A.card = p ^ v * s) :
    IsSpectral (p ^ n * s * t) A ↔ Tiles (p ^ n * s * t) A := by
  sorry

/-- At the prescribed size the spectrum determines a common tiling complement. -/
theorem theoremB_common_complement {p n s t v : ℕ} (hp : p.Prime)
    (hst : s.Coprime t) (hm : p.Coprime (s * t)) (hlt : 2 ^ padicValNat 2 t < p)
    [NeZero (p ^ n * s * t)] {A B : Finset (ZMod (p ^ n * s * t))}
    (hk : A.card = p ^ v * s) (h : IsSpectralPair (p ^ n * s * t) A B) :
    TilesWith (p ^ n * s * t) A (commonComplementB p n s t B) := by
  sorry

/-- Reduction modulo pⁿs is injective on each set and preserves their spectral pairing. -/
theorem theoremB_projection {p n s t v : ℕ} (hp : p.Prime) (hv : v ≤ n) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hst : s.Coprime t) (hm : p.Coprime (s * t)) (hlt : 2 ^ padicValNat 2 t < p)
    [NeZero (p ^ n * s * t)] [NeZero (p ^ n * s)] {A B : Finset (ZMod (p ^ n * s * t))}
    (hk : A.card = p ^ v * s) (h : IsSpectralPair (p ^ n * s * t) A B) :
    let π := ZMod.castHom (dvd_mul_right (p ^ n * s) t) (ZMod (p ^ n * s))
    Set.InjOn π ↑A ∧ Set.InjOn π ↑B ∧ IsSpectralPair (p ^ n * s) (A.image π) (B.image π) := by
  sorry

/-- Theorem C. For odd p, the sufficient bound is p > gcd(2,m) q^(a−1) for odd q
and p > 2ᵃ for q = 2. -/
theorem theoremC {p n q a m : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpodd : Odd p) (hn : 1 ≤ n) (ha : 1 ≤ a) (hm : Squarefree m) (hcop : (p * q).Coprime m)
    (hodd : q ≠ 2 → Nat.gcd 2 m * q ^ (a - 1) < p) (htwo : q = 2 → 2 ^ a < p)
    [NeZero (p ^ n * q ^ a * m)] : FugledeHolds (p ^ n * q ^ a * m) := by
  sorry

/-- Under the bounds of C, one complement uses the zero levels of B at both primes. -/
theorem theoremC_common_complement {p n q a m : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpodd : Odd p) (hn : 1 ≤ n) (ha : 1 ≤ a) (hm : Squarefree m) (hcop : (p * q).Coprime m)
    (hodd : q ≠ 2 → Nat.gcd 2 m * q ^ (a - 1) < p) (htwo : q = 2 → 2 ^ a < p)
    [NeZero (p ^ n * q ^ a * m)] (B A : Finset (ZMod (p ^ n * q ^ a * m)))
    (h : IsSpectralPair (p ^ n * q ^ a * m) A B) :
    TilesWith (p ^ n * q ^ a * m) A (commonComplementC p n q a m B) := by
  sorry

/-- Every tile in C is spectral without parity or size bounds, even for zero exponents. -/
theorem theoremC_tile_to_spectral {p n q a m : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hm : Squarefree m) (hcop : (p * q).Coprime m) [NeZero (p ^ n * q ^ a * m)]
    {A : Finset (ZMod (p ^ n * q ^ a * m))} (h : Tiles (p ^ n * q ^ a * m) A) :
    IsSpectral (p ^ n * q ^ a * m) A := by
  sorry

end Results
end FugledeCyclic
