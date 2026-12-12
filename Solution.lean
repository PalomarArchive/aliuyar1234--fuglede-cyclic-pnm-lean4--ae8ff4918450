module

public import FugledeCyclic

public section

/-!
# Proofs of the nine statements in Challenge

The proof modules supply the definitions and results independently of Challenge.
For the projection statement we identify reduction with the quotient homomorphism.
-/

namespace FugledeCyclic.Results

theorem theoremA {p n m : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hm : Squarefree m)
    (hcop : p.Coprime m) [NeZero (p ^ n * m)] :
    FugledeHolds (p ^ n * m) := by
  exact FugledeCyclic.theoremA hp hn hm hcop

theorem theoremA_size_dvd {p n m : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hm : Squarefree m)
    (hcop : p.Coprime m) [NeZero (p ^ n * m)]
    (A : Finset (ZMod (p ^ n * m))) (h : IsSpectral (p ^ n * m) A) :
    A.card ∣ p ^ n * m := by
  exact FugledeCyclic.theoremA_size_dvd hp hn hm hcop A h

theorem theoremA_common_complement {p n m : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hm : Squarefree m)
    (hcop : p.Coprime m) [NeZero (p ^ n * m)]
    (B A : Finset (ZMod (p ^ n * m))) (h : IsSpectralPair (p ^ n * m) A B) :
    TilesWith (p ^ n * m) A (commonComplementA p n m B) := by
  exact FugledeCyclic.theoremA_common_complement hp hn hm hcop B A h

theorem theoremB {p n s t v : ℕ} (hp : p.Prime) (hv : v ≤ n) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hst : s.Coprime t) (hm : p.Coprime (s * t)) (hlt : 2 ^ padicValNat 2 t < p)
    [NeZero (p ^ n * s * t)] (A : Finset (ZMod (p ^ n * s * t)))
    (ha : A.Nonempty) (hk : A.card = p ^ v * s) :
    IsSpectral (p ^ n * s * t) A ↔ Tiles (p ^ n * s * t) A := by
  exact FugledeCyclic.theoremB hp hv hs ht hst hm hlt A ha hk

theorem theoremB_common_complement {p n s t v : ℕ} (hp : p.Prime)
    (hst : s.Coprime t) (hm : p.Coprime (s * t)) (hlt : 2 ^ padicValNat 2 t < p)
    [NeZero (p ^ n * s * t)] {A B : Finset (ZMod (p ^ n * s * t))}
    (hk : A.card = p ^ v * s) (h : IsSpectralPair (p ^ n * s * t) A B) :
    TilesWith (p ^ n * s * t) A (commonComplementB p n s t B) := by
  exact FugledeCyclic.theoremB_common_complement hp hm hst hlt hk h

theorem theoremB_projection {p n s t v : ℕ} (hp : p.Prime) (hv : v ≤ n) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hst : s.Coprime t) (hm : p.Coprime (s * t)) (hlt : 2 ^ padicValNat 2 t < p)
    [NeZero (p ^ n * s * t)] [NeZero (p ^ n * s)] {A B : Finset (ZMod (p ^ n * s * t))}
    (hk : A.card = p ^ v * s) (h : IsSpectralPair (p ^ n * s * t) A B) :
    let π := ZMod.castHom (dvd_mul_right (p ^ n * s) t) (ZMod (p ^ n * s))
    Set.InjOn π ↑A ∧ Set.InjOn π ↑B ∧ IsSpectralPair (p ^ n * s) (A.image π) (B.image π) := by
  have hh := FugledeCyclic.theoremB_projection hp hv hs ht hst hm hlt hk h
  have he : red (N := p^n*s*t) (p^n*s) =
      ZMod.castHom (dvd_mul_right (p^n*s) t) (ZMod (p^n*s)) :=
    funext (red_eq (dvd_mul_right (p^n*s) t))
  unfold Projects at hh
  rwa [he] at hh

theorem theoremC {p n q a m : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpodd : Odd p) (hn : 1 ≤ n) (ha : 1 ≤ a) (hm : Squarefree m) (hcop : (p * q).Coprime m)
    (hodd : q ≠ 2 → Nat.gcd 2 m * q ^ (a - 1) < p) (htwo : q = 2 → 2 ^ a < p)
    [NeZero (p ^ n * q ^ a * m)] : FugledeHolds (p ^ n * q ^ a * m) := by
  exact FugledeCyclic.theoremC hp hq hpq hpodd hn ha hm hcop hodd htwo

theorem theoremC_common_complement {p n q a m : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpodd : Odd p) (hn : 1 ≤ n) (ha : 1 ≤ a) (hm : Squarefree m) (hcop : (p * q).Coprime m)
    (hodd : q ≠ 2 → Nat.gcd 2 m * q ^ (a - 1) < p) (htwo : q = 2 → 2 ^ a < p)
    [NeZero (p ^ n * q ^ a * m)] (B A : Finset (ZMod (p ^ n * q ^ a * m)))
    (h : IsSpectralPair (p ^ n * q ^ a * m) A B) :
    TilesWith (p ^ n * q ^ a * m) A (commonComplementC p n q a m B) := by
  exact FugledeCyclic.theoremC_common_complement hp hq hpq hpodd hn ha hm hcop hodd htwo B A h

theorem theoremC_tile_to_spectral {p n q a m : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hm : Squarefree m) (hcop : (p * q).Coprime m) [NeZero (p ^ n * q ^ a * m)]
    {A : Finset (ZMod (p ^ n * q ^ a * m))} (h : Tiles (p ^ n * q ^ a * m) A) :
    IsSpectral (p ^ n * q ^ a * m) A := by
  exact FugledeCyclic.theoremC_tile_to_spectral hp hq hpq hm hcop h

end FugledeCyclic.Results
