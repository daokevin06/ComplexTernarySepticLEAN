import TernarySeptic.Chain
import TernarySeptic.Scalars

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace TernarySeptic
open MvPolynomial

/-- Choose a pencil parameter, fixing both the coefficients and the values
at a finite list of points. The parameter may still be differentiated. -/
theorem choose_parameter_avoiding (bad : Finset ℂ) (q A B : Polynomial) (u : Finset (Fin 3 → ℂ))
    (hb : ∀ x ∈ u, eval x B ≠ 0) :
    ∃ t : ℂ, t ∉ bad ∧ (∀ x ∈ u, eval x (A + C t * (B - A)) ≠ 0) ∧
    ∀ x : Fin 3 → ℂ, eval x q = 0 → eval x (A + C t * (B - A)) = 0 →
      (∃ i, eval x (pderiv i q) ≠ 0) → (eval x A = 0 → eval x B ≠ 0) →
      ∃ i j : Fin 3, eval x (pderiv i q * pderiv j (A + C t * (B - A)) -
        pderiv j q * pderiv i (A + C t * (B - A))) ≠ 0 := by
  classical
  obtain ⟨s, hs⟩ := chain_constants q
  obtain ⟨v, hv⟩ := chain_constants A
  obtain ⟨w, hw⟩ := chain_constants (B - A)
  let E := s ∪ v ∪ w ∪ u.image (fun x => eval x A) ∪ u.image (fun x => eval x (B - A))
  obtain ⟨d, t, ht, h⟩ := exists_scalar_derivation (E ∪ bad)
  have htBad : t ∉ bad := fun hmem => ht (h t (Finset.mem_union_right _ hmem))
  have hd : ∀ x ∈ E, d x = 0 := fun x hx => h x (Finset.mem_union_left _ hx)
  unfold E at hd
  simp only [Finset.forall_mem_union, Finset.forall_mem_image] at hd
  refine ⟨t, htBad, ?_, ?_⟩
  · intro x hx he
    rw [map_add, map_mul, eval_C] at he
    have he' := congrArg d he
    rw [map_add, d.leibniz, hd.1.2 hx, hd.2 hx, smul_eq_mul, smul_eq_mul,
      mul_zero, zero_add, zero_add, map_zero] at he'
    have hz := (mul_eq_zero.mp he').resolve_right ht
    rw [hz, mul_zero, add_zero] at he
    rw [map_sub, he, sub_zero] at hz
    exact hb x hx hz
  intro x hq hr hn hAB
  have hq' := hs d hd.1.1.1.1 x
  rw [hq, map_zero] at hq'
  apply minor_of_variation hn hq'.symm
  intro hz
  have he := variation_pencil d x A (B - A) t (hv d hd.1.1.1.2 x) (hw d hd.1.1.2 x)
  rw [hr, map_zero, hz, zero_add] at he
  have hba := (mul_eq_zero.mp he.symm).resolve_right ht
  rw [map_add, map_mul, hba, mul_zero, add_zero] at hr
  rw [map_sub, hr, sub_zero] at hba
  exact hAB hr hba

theorem choose_parameter (q A B : Polynomial) (u : Finset (Fin 3 → ℂ))
    (hb : ∀ x ∈ u, eval x B ≠ 0) :
    ∃ t : ℂ, (∀ x ∈ u, eval x (A + C t * (B - A)) ≠ 0) ∧
    ∀ x : Fin 3 → ℂ, eval x q = 0 → eval x (A + C t * (B - A)) = 0 →
      (∃ i, eval x (pderiv i q) ≠ 0) → (eval x A = 0 → eval x B ≠ 0) →
      ∃ i j : Fin 3, eval x (pderiv i q * pderiv j (A + C t * (B - A)) -
        pderiv j q * pderiv i (A + C t * (B - A))) ≠ 0 := by
  obtain ⟨t, _, he⟩ := choose_parameter_avoiding ∅ q A B u hb
  exact ⟨t, he⟩

end TernarySeptic
end
