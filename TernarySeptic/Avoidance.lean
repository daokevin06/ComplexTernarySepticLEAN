import TernarySeptic.FiniteBase
import TernarySeptic.Lifting
import TernarySeptic.Lines

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace TernarySeptic

open MvPolynomial Module

theorem nonzero_line_through (p q : Fin 3 → ℂ) :
    ∃ L : Polynomial, L.IsHomogeneous 1 ∧ L ≠ 0 ∧ eval p L = 0 ∧ eval q L = 0 := by
  let B := (pointEval 1 p).prod (pointEval 1 q)
  have h := B.finrank_range_add_finrank_ker
  have hl := (LinearMap.range B).finrank_le
  rw [finrank_prod, Module.finrank_self] at hl
  rw [finrank_forms] at h
  have hp : 0 < finrank ℂ (LinearMap.ker B) := by
    norm_num [Nat.choose] at h hl
    omega
  haveI : Nontrivial (LinearMap.ker B) := Module.nontrivial_of_finrank_pos (R := ℂ) hp
  obtain ⟨L, hL⟩ := exists_ne (0 : LinearMap.ker B)
  have hz : B L.val = 0 := L.property
  exact ⟨L.val.val, L.val.property, fun e => hL (Subtype.ext (Subtype.ext e)),
    congrArg Prod.fst hz, congrArg Prod.snd hz⟩

theorem lift_nonzero {F D : Polynomial} {b : ℕ} {y : Fin 3 → ℂ}
    (hy : y ≠ 0) (hl : Lifts F b D y) : D ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  change y i ≠ 0 at hi
  have hx : (X i ^ (7 - b) : Polynomial).IsHomogeneous (7 - b) := by
    simpa only [one_mul] using (isHomogeneous_X ℂ i).pow (7 - b)
  have he := hl.2 _ hx
  intro h
  rw [h, zero_mul, map_zero, map_pow, eval_X] at he
  exact pow_ne_zero _ hi he.symm

theorem apolar_of_lift_times_line {F D L : Polynomial} {k : ℕ} {y : Fin 3 → ℂ}
    (hk : k ≤ 3) (hD : Lifts F k D y) (hL : L.IsHomogeneous 1) (hy : eval y L = 0) :
    Apolar F (k + 1) (D * L) := by
  refine ⟨hD.1.mul hL, ?_⟩
  intro H hH
  have hd := hL.mul hH
  rw [show 1 + (7 - (k + 1)) = 7 - k by omega] at hd
  rw [mul_assoc, hD.2 _ hd, map_mul, hy, zero_mul]

/-- A base point forces an independent second equation in the degree of q. -/
theorem second_equation {F q : Polynomial} {k : ℕ} {y : Fin 3 → ℂ}
    (hk : k ≤ 3) (hq : q ≠ 0) (hy : y ≠ 0)
    (hb : IsBasePoint (pairing F) k (7 - k) y) :
    ∃ R : Polynomial, Apolar F (k + 1) R ∧ ∀ c : ℂ, R ≠ C c * q := by
  obtain ⟨D, hd⟩ : ∃ D, Lifts F k D y := (lift_iff (pairing F) k (7 - k) y).mpr hb
  have hex : ∃ z : Fin 3 → ℂ, eval z q ≠ 0 := by
    by_contra! h
    apply hq
    rw [MvPolynomial.funext_iff]
    intro z
    rw [h z, map_zero]
  obtain ⟨z, hz⟩ := hex
  obtain ⟨L, hl, hn, hly, hlz⟩ := nonzero_line_through y z
  refine ⟨D * L, apolar_of_lift_times_line hk hd hl hly, ?_⟩
  intro c hc
  have e := congrArg (eval z) hc
  rw [map_mul, map_mul, eval_C, hlz, mul_zero] at e
  have hc0 := (mul_eq_zero.mp e.symm).resolve_right hz
  rw [hc0, map_zero, zero_mul] at hc
  exact mul_ne_zero (lift_nonzero hy hd) hn hc

/-- One nonzero polynomial encodes avoidance of all the lifted operators.
At a point outside its zero set, every lift is nonzero on the old base. -/
theorem avoid_lifts {F : Polynomial} {k : ℕ} (hk : k ≤ 3) :
    ∃ W : Polynomial, W ≠ 0 ∧ ∀ p : Fin 3 → ℂ, eval p W ≠ 0 →
      ∀ R : Polynomial, Lifts F (7 - k) R p →
      ∀ y : Fin 3 → ℂ, y ≠ 0 → IsBasePoint (pairing F) k (7 - k) y → eval y R ≠ 0 := by
  classical
  obtain ⟨u, hu, hcover⟩ := finite_projective_base (pairing F) k (7 - k) hk (by omega)
  have hD (y : ↥u) : ∃ D, Lifts F k D y.val :=
    (lift_iff (pairing F) k (7 - k) y.val).mpr (hu _ y.property).2
  choose D hd using hD
  refine ⟨∏ y, D y, Finset.prod_ne_zero_iff.mpr ?_, ?_⟩
  · exact fun y _ => lift_nonzero (hu _ y.property).1 (hd y)
  intro p hp R hR y hy hbase
  obtain ⟨z, hz, c, hc, rfl⟩ := hcover y hy hbase
  have h := hd (⟨z, hz⟩ : u)
  have he := h.reciprocity (by omega) hR
  rw [eval_smul_of_homogeneous hR.1]
  apply mul_ne_zero (pow_ne_zero _ hc)
  rw [← he]
  rw [map_prod] at hp
  exact Finset.prod_ne_zero_iff.mp hp _ (Finset.mem_univ _)

end TernarySeptic
end
