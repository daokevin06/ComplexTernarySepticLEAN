import TernarySeptic.Basic

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace TernarySeptic
open MvPolynomial

/-- Directional derivative in the direction obtained by differentiating the coordinates. -/
def variation (d : Derivation ℚ ℂ ℂ) (p : Fin 3 → ℂ) (q : Polynomial) : ℂ :=
  ∑ i, eval p (pderiv i q) * d (p i)

theorem variation_add (d : Derivation ℚ ℂ ℂ) (p : Fin 3 → ℂ) (U V : Polynomial) :
    variation d p (U + V) = variation d p U + variation d p V := by
  simp only [variation, map_add, add_mul, Finset.sum_add_distrib]

theorem variation_mul (d : Derivation ℚ ℂ ℂ) (p : Fin 3 → ℂ) (U V : Polynomial) :
    variation d p (U * V) = eval p U * variation d p V + eval p V * variation d p U := by
  unfold variation
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [pderiv_mul, map_add, map_mul, map_mul]
  ring

/-- A derivation fixing finitely many scalars differentiates evaluation of
a given polynomial by the ordinary chain rule. -/
theorem chain_constants (U : Polynomial) :
    ∃ s : Finset ℂ, ∀ d : Derivation ℚ ℂ ℂ, (∀ x ∈ s, d x = 0) →
      ∀ p : Fin 3 → ℂ, d (eval p U) = variation d p U := by
  classical
  induction U using MvPolynomial.induction_on with
  | C x =>
    refine ⟨{x}, fun d hd p => ?_⟩
    rw [eval_C, hd x (Finset.mem_singleton_self _)]
    simp [variation]
  | add U V hu hv =>
    obtain ⟨u, hu⟩ := hu
    obtain ⟨v, hv⟩ := hv
    refine ⟨u ∪ v, fun d hd p => ?_⟩
    rw [map_add, map_add, variation_add, hu d (fun x hx => hd x (Finset.mem_union_left _ hx)),
      hv d (fun x hx => hd x (Finset.mem_union_right _ hx))]
  | mul_X U i hu =>
    obtain ⟨s, hs⟩ := hu
    refine ⟨s, fun d hd p => ?_⟩
    have hX : variation d p (X i) = d (p i) := by
      simp [variation, pderiv_X, Pi.single_apply]
    rw [map_mul, d.leibniz, smul_eq_mul, smul_eq_mul, variation_mul, hX, eval_X, hs d hd]

theorem variation_pencil (d : Derivation ℚ ℂ ℂ) (p : Fin 3 → ℂ)
    (A B : Polynomial) (t : ℂ)
    (ha : d (eval p A) = variation d p A) (hb : d (eval p B) = variation d p B) :
    d (eval p (A + C t * B)) =
      variation d p (A + C t * B) + eval p B * d t := by
  have hc : variation d p (C t) = 0 := by simp [variation]
  rw [map_add, map_mul, eval_C, map_add, d.leibniz, ha, hb, variation_add, variation_mul,
    hc, eval_C, smul_eq_mul, smul_eq_mul]
  ring

/-- Two proportional gradients vanish simultaneously on a tangent direction
when the first gradient is nonzero. -/
theorem minor_of_variation {d : Derivation ℚ ℂ ℂ} {p : Fin 3 → ℂ} {q R : Polynomial}
    (hs : ∃ i, eval p (pderiv i q) ≠ 0)
    (hq : variation d p q = 0) (hr : variation d p R ≠ 0) :
    ∃ i j : Fin 3, eval p (pderiv i q * pderiv j R - pderiv j q * pderiv i R) ≠ 0 := by
  obtain ⟨i, hi⟩ := hs
  by_contra! h
  have he : eval p (pderiv i q) * variation d p R =
      eval p (pderiv i R) * variation d p q := by
    unfold variation
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hj := h i j
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at hj
    rw [← mul_assoc, hj, mul_comm (eval p (pderiv j q)), mul_assoc]
  rw [hq, mul_zero] at he
  exact mul_ne_zero hi hr he

end TernarySeptic
end
