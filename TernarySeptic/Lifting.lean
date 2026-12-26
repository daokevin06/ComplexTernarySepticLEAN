import TernarySeptic.Transpose
import TernarySeptic.Pairing
import TernarySeptic.RankSum

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace TernarySeptic
open MvPolynomial

/-- The degree-a equations in the apolar ideal of a septic, via the perfect
pairing in degree seven. -/
def Apolar (F : Polynomial) (a : ℕ) (q : Polynomial) : Prop :=
  q.IsHomogeneous a ∧ ∀ D : Polynomial, D.IsHomogeneous (7 - a) → pairing F (q * D) = 0

/-- The normalized contraction of R against F represents evaluation at p. -/
def Lifts (F : Polynomial) (b : ℕ) (R : Polynomial) (p : Fin 3 → ℂ) : Prop :=
  R.IsHomogeneous b ∧
    ∀ D : Polynomial, D.IsHomogeneous (7 - b) → pairing F (R * D) = eval p D

theorem lift_of_vanishing {F : Polynomial} {b : ℕ} (hb : b ≤ 7) (p : Fin 3 → ℂ)
    (h : ∀ D : Polynomial, Apolar F (7 - b) D → eval p D = 0) :
    ∃ R : Polynomial, Lifts F b R p := by
  apply (lift_iff (pairing F) b (7 - b) p).mpr
  intro D hD hzero
  apply h D
  refine ⟨hD, ?_⟩
  rw [show 7 - (7 - b) = b by omega]
  intro R hR
  rw [mul_comm]
  exact hzero R hR

theorem lift_below_minimal_degree {F : Polynomial} {b : ℕ} (hb : b ≤ 7)
    (h : ∀ D : Polynomial, Apolar F (7 - b) D → D = 0) (p : Fin 3 → ℂ) :
    ∃ R : Polynomial, Lifts F b R p := by
  apply lift_of_vanishing hb
  intro D hD
  rw [h D hD, map_zero]

theorem Lifts.add_apolar {F R A : Polynomial} {b : ℕ} {p : Fin 3 → ℂ}
    (hR : Lifts F b R p) (hA : Apolar F b A) : Lifts F b (R + A) p := by
  refine ⟨hR.1.add hA.1, ?_⟩
  intro D hD
  rw [add_mul, map_add, hR.2 D hD, hA.2 D hD, add_zero]

theorem Lifts.reciprocity {F R D : Polynomial} {b : ℕ} {p y : Fin 3 → ℂ}
    (hb : b ≤ 7) (hR : Lifts F b R p) (hD : Lifts F (7 - b) D y) :
    eval y R = eval p D := by
  have hr : R.IsHomogeneous (7 - (7 - b)) := by
    rw [show 7 - (7 - b) = b by omega]
    exact hR.1
  rw [← hD.2 R hr, mul_comm D R, hR.2 D hD.1]

/-- Removing one power changes the normalized functional by one evaluation. -/
theorem pairing_remove (F : Polynomial) (p : Fin 3 → ℂ) (c : ℂ)
    {D : Polynomial} (hD : D.IsHomogeneous 7) :
    pairing (F - C c * linearForm p ^ 7) D = pairing F D - c * eval p D := by
  rw [← MvPolynomial.smul_eq_C_mul, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, pairing_power p hD]

theorem Apolar.remove {F q : Polynomial} {a : ℕ} {p : Fin 3 → ℂ}
    (h : Apolar F a q) (ha : a ≤ 7) (hp : eval p q = 0) (c : ℂ) :
    Apolar (F - C c * linearForm p ^ 7) a q := by
  refine ⟨h.1, ?_⟩
  intro D hD
  have hprod := h.1.mul hD
  rw [Nat.add_sub_of_le ha] at hprod
  rw [pairing_remove F p c hprod, map_mul (eval p), hp, zero_mul, mul_zero, sub_zero, h.2 D hD]

theorem Lifts.remove {F R : Polynomial} {b : ℕ} {p : Fin 3 → ℂ}
    (h : Lifts F b R p) (hb : b ≤ 7) (hp : eval p R ≠ 0) :
    Apolar (F - C (eval p R)⁻¹ * linearForm p ^ 7) b R := by
  refine ⟨h.1, ?_⟩
  intro D hD
  have hprod := h.1.mul hD
  rw [Nat.add_sub_of_le hb] at hprod
  rw [pairing_remove F p _ hprod, map_mul (eval p), inv_mul_cancel_left₀ hp, h.2 D hD, sub_self]

end TernarySeptic
end
