import TernarySeptic.DoubleSystem
import TernarySeptic.Coprime
import TernarySeptic.Minimal

/-!
# Lifting the smaller binary generator

The minimality condition also rules out base points for the complementary
apolar system. This lets that system supply the second equation directly.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

noncomputable section
namespace TernarySeptic.Double
open MvPolynomial Module

theorem no_base {F L : Polynomial} {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 3)
    (hL : L.IsHomogeneous 1) (hp : Prime L)
    (hf : binary (polar F L) L) (hm : minimal (polar F L) L k) :
    ∀ y : Fin 3 → ℂ, y ≠ 0 → ¬ IsBasePoint (pairing F) k (7-k) y := by
  intro y hy hb
  obtain ⟨D,hd⟩ : ∃ D, Lifts F k D y := (lift_iff (pairing F) k (7-k) y).mpr hb
  have he : eval y L = 0 := by
    have ha : (L ^ (7-k)).IsHomogeneous (7-k) := by
      simpa only [one_mul] using hL.pow (7-k)
    have hzero := hb _ ha (by
      intro U hU
      have hpow : L ^ (7-k) = L * (L * L ^ (5-k)) := by
        rw [← pow_succ', ← pow_succ', show 5-k+1+1 = 7-k by omega]
      have hh := hU.mul (hL.pow (5-k))
      rw [show k + 1 * (5-k) = 5 by omega] at hh
      rw [hpow, show U * (L * (L * L ^ (5-k))) = L * (L * (U * L ^ (5-k))) by ring]
      exact hf _ hh)
    rw [map_pow] at hzero
    by_contra h
    exact pow_ne_zero _ h hzero
  have hdiv : L ∣ D := by
    apply hm
    refine ⟨hd.1, ?_⟩
    intro B hB
    have hh := hL.mul hB
    rw [show 1 + (6-k) = 7-k by omega] at hh
    rw [polar_apply, mul_left_comm, hd.2 _ hh, map_mul, he, zero_mul]
  obtain ⟨T,hT,hDT⟩ := divide_line hL hk hd.1 hdiv
  obtain ⟨N,hN,hyN,hnd⟩ := exists_line_not_dvd hp y
  have ht : L ∣ T * N := by
    apply hm
    refine ⟨by simpa only [Nat.sub_add_cancel hk] using hT.mul hN, ?_⟩
    intro B hB
    have hh := hN.mul hB
    rw [show 1 + (6-k) = 7-k by omega] at hh
    rw [polar_apply, mul_assoc T, ← mul_assoc L, ← hDT, hd.2 _ hh,
      map_mul, hyN, zero_mul]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
  change y i ≠ 0 at hi
  have hd' := hd.2 _ (isHomogeneous_X_pow i (7-k))
  rw [map_pow, eval_X, hDT, mul_assoc] at hd'
  apply pow_ne_zero (7-k) hi
  rw [← hd']
  have ht' : L ∣ T * X i ^ (7-k) :=
    dvd_mul_of_dvd_left ((hp.dvd_or_dvd ht).resolve_right hnd) _
  have hth := hT.mul (isHomogeneous_X_pow i (7-k))
  rw [show k-1+(7-k) = 6 by omega] at hth
  obtain ⟨U,hU,hTU⟩ := divide_line hL (by decide : 1 ≤ 6) hth ht'
  rw [hTU]
  exact hf U hU

private theorem vanishing {F L q : Polynomial} {a : ℕ}
    (ha : 2 ≤ a) (ha' : a ≤ 4) (hL : L.IsHomogeneous 1) (hp : Prime L)
    (hf : binary (polar F L) L) (hm : minimal (polar F L) L (a-1))
    (hq : kills (polar F L) a q) (hn : ¬ L ∣ q)
    (hc : a ≤ 3 → ∀ B : Polynomial, B.IsHomogeneous (7-2*a) → pairing F (q*q*B) = 0)
    {P : Polynomial} (hP : kills (polar F L) (7-a) P) :
    pairing F (q * P) = 0 := by
  have hlin (A : Polynomial) (hA : A.IsHomogeneous (6-a)) :
      pairing F (q * (L * A)) = 0 := by
    rw [mul_left_comm]
    exact hq.2 A hA
  by_cases ht : a ≤ 3
  · obtain ⟨A,B,hA,hB,h⟩ := complementary_relation ha ht hL hp hf hm hq hn hP
    rw [h, mul_add, map_add, hlin A hA, ← mul_assoc, hc ht B hB, add_zero]
  have he : a = 4 := by omega
  subst a
  obtain ⟨A,hA,e⟩ := divide_line hL (by decide : 1 ≤ 3) hP.1 (hm _ hP)
  rw [e]
  exact hlin A hA

theorem lift_equation {F L q : Polynomial} {a : ℕ}
    (ha : 2 ≤ a) (ha' : a ≤ 4) (hL : L.IsHomogeneous 1) (hp : Prime L)
    (hf : binary (polar F L) L) (hm : minimal (polar F L) L (a-1))
    (hq : kills (polar F L) a q) (hn : ¬ L ∣ q)
    (hc : a ≤ 3 → ∀ B : Polynomial, B.IsHomogeneous (7-2*a) → pairing F (q*q*B) = 0) :
    ∃ Q : Polynomial, Apolar F a Q ∧ ¬ L ∣ Q := by
  let K := contraction (pairing F) a (7-a) (⟨q,hq.1⟩ : Forms a)
  have hmem : K ∈ LinearMap.range (contraction (polar F L) (a-1) (7-a)) := by
    rw [contraction_range, Submodule.mem_dualAnnihilator]
    intro P hP
    apply vanishing ha ha' hL hp hf hm hq hn hc (P := P.val)
    exact (ker_iff (k := 7-a) (n := a-1) (by omega)).mp hP
  obtain ⟨U,hU⟩ := hmem
  have hu : (L * U.val).IsHomogeneous a := by
    have hu := hL.mul (show U.val.IsHomogeneous (a-1) from U.property)
    rwa [show 1+(a-1) = a by omega] at hu
  refine ⟨q - L * U.val, ⟨hq.1.sub hu, ?_⟩, ?_⟩
  · intro P hP
    rw [sub_mul, map_sub, sub_eq_zero, mul_assoc]
    exact (LinearMap.congr_fun hU (⟨P,hP⟩ : Forms (7-a))).symm
  · intro hd
    exact hn ((dvd_sub_left (dvd_mul_right L U.val)).mp hd)

theorem reduced_lift {F L Q : Polynomial} {a : ℕ} (ha : 2 ≤ a) (ha' : a ≤ 4)
    (hL : L.IsHomogeneous 1) (hp : Prime L) (hf : binary (polar F L) L)
    (hQ : Apolar F a Q) (hn : ¬ L ∣ Q) : ∃ R : Polynomial, Apolar F a R ∧ Squarefree R := by
  have hA : Apolar F a (L^a) := by
    refine ⟨by simpa only [one_mul] using hL.pow a, ?_⟩
    intro D hD
    have hh := (hL.pow (a-2)).mul hD
    rw [show 1 * (a-2) + (7-a) = 5 by omega] at hh
    have he : L^a = L * (L * L^(a-2)) := by
      rw [← pow_succ', ← pow_succ', show a-2+1+1 = a by omega]
    rw [he, mul_assoc, mul_assoc]
    exact hf _ hh
  have hi (c : ℂ) : Q ≠ C c * L^a := by
    intro e
    apply hn
    rw [e]
    exact dvd_mul_of_dvd_right (dvd_pow_self L (by omega : a ≠ 0)) _
  have hr : IsRelPrime L Q := hp.irreducible.isRelPrime_iff_not_dvd.mpr hn
  have hr' : IsRelPrime (L^a) Q := hr.pow_left
  have hcommon (D : Polynomial) (h1 : D*D ∣ L^a) (h2 : D*D ∣ Q) : IsUnit D :=
    hr' ((dvd_mul_right _ _).trans h1) ((dvd_mul_right _ _).trans h2)
  obtain ⟨i,hi'⟩ := exists_wronskian (pow_ne_zero a hp.ne_zero) hi
  obtain ⟨c,hc⟩ := (pencil_squarefree hi' hcommon).exists_notMem
  refine ⟨_, hA.pencil hQ c, ?_⟩
  by_contra h
  exact hc h

end TernarySeptic.Double
end
