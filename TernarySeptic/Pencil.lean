import TernarySeptic.Basic

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace TernarySeptic

open MvPolynomial UniqueFactorizationMonoid

namespace Pencil

abbrev Index := Fin 3 →₀ ℕ

private def filterTerm (i : Fin 3) (a : ℕ) (P : Polynomial) : Polynomial :=
  X i * pderiv i P - C (a : ℂ) * P

theorem coeff_euler (m : Index) (i : Fin 3) (P : Polynomial) :
    coeff m (X i * pderiv i P) = (m i : ℂ) * coeff m P := by
  induction P using MvPolynomial.induction_on' with
  | monomial n c =>
    rw [X_mul_pderiv_monomial, coeff_smul, nsmul_eq_mul, coeff_monomial]
    split
    · subst n
      rfl
    · rw [mul_zero, mul_zero]
  | add A B ha hb =>
    rw [map_add, mul_add, coeff_add, coeff_add, ha, hb, mul_add]

private theorem coeff_filter (m : Index) (i : Fin 3) (a : ℕ) (P : Polynomial) :
    coeff m (filterTerm i a P) = ((m i : ℂ) - a) * coeff m P := by
  unfold filterTerm
  rw [coeff_sub, coeff_euler, coeff_C_mul, sub_mul]

/-- When every Wronskian vanishes, the proportionality relation is
preserved by differentiation and hence by each shifted Euler operator. -/
private theorem filter_preserves {q R A B : Polynomial} (hq : q ≠ 0)
    (h : ∀ i : Fin 3, q * pderiv i R = R * pderiv i q)
    (hAB : q * B = R * A) (i : Fin 3) (a : ℕ) :
    q * filterTerm i a B = R * filterTerm i a A := by
  have hd := congrArg (pderiv i) hAB
  rw [pderiv_mul, pderiv_mul] at hd
  have h' : q * pderiv i B = R * pderiv i A := by
    apply mul_left_cancel₀ hq
    linear_combination q * hd - pderiv i q * hAB + A * h i
  unfold filterTerm
  linear_combination X i * h' - C (a : ℂ) * hAB

/-- Kill every exponent except m, one at a time. -/
private theorem coefficient_relation {q R : Polynomial} (hq : q ≠ 0)
    (h : ∀ i : Fin 3, q * pderiv i R = R * pderiv i q)
    (m : Index) (s : Finset Index) (hm : m ∉ s)
    (A B : Polynomial) (hAB : q * B = R * A)
    (hA : ∀ n, n ≠ m → n ∉ s → coeff n A = 0)
    (hB : ∀ n, n ≠ m → n ∉ s → coeff n B = 0) :
    q * C (coeff m B) = R * C (coeff m A) := by
  classical
  induction s using Finset.induction_on generalizing A B with
  | empty =>
    have mono (P : Polynomial) (hP : ∀ n, n ≠ m → n ∉ (∅ : Finset Index) → coeff n P = 0) :
        C (coeff m P) * monomial m 1 = P := by
      apply MvPolynomial.ext
      intro n
      rw [coeff_C_mul, coeff_monomial]
      split
      · subst n
        rw [mul_one]
      · next hn => rw [mul_zero, hP n (Ne.symm hn) (Finset.notMem_empty _)]
    have nz : (monomial m (1 : ℂ) : Polynomial) ≠ 0 := by
      intro hz
      have e := congrArg (coeff m) hz
      simp at e
    apply mul_right_cancel₀ nz
    rw [mul_assoc, mul_assoc, mono B hB, mono A hA, hAB]
  | @insert n s _ ih =>
    have hmn : m ≠ n := fun e => hm (Finset.mem_insert.mpr (Or.inl e))
    obtain ⟨i, hi⟩ : ∃ i, m i ≠ n i := by
      by_contra! he
      exact hmn (Finsupp.ext he)
    have step (P : Polynomial) (hP : ∀ d, d ≠ m → d ∉ insert n s → coeff d P = 0) :
        ∀ d, d ≠ m → d ∉ s → coeff d (filterTerm i (n i) P) = 0 := by
      intro d hdm hds
      rw [coeff_filter]
      by_cases e : d = n
      · rw [e, sub_self, zero_mul]
      · rw [hP d hdm (by simpa only [Finset.mem_insert, not_or] using And.intro e hds), mul_zero]
    have he := ih (fun hms => hm (Finset.mem_insert_of_mem hms)) _ _
      (filter_preserves hq h hAB i (n i)) (step A hA) (step B hB)
    have hc : (C ((m i : ℂ) - n i) : Polynomial) ≠ 0 := by
      exact C_ne_zero.mpr (sub_ne_zero.mpr (by exact_mod_cast hi))
    rw [coeff_filter, coeff_filter, map_mul, map_mul, mul_left_comm q,
      mul_left_comm R] at he
    exact mul_left_cancel₀ hc he

end Pencil

/-- Independent polynomials have a nonzero first Wronskian. -/
theorem exists_wronskian {q R : Polynomial} (hq : q ≠ 0)
    (hi : ∀ c : ℂ, R ≠ C c * q) :
    ∃ i : Fin 3, q * pderiv i R - R * pderiv i q ≠ 0 := by
  classical
  by_contra! hz
  have h : ∀ i : Fin 3, q * pderiv i R = R * pderiv i q :=
    fun i => sub_eq_zero.mp (hz i)
  obtain ⟨m, hm⟩ : ∃ m, coeff m q ≠ 0 := by
    by_contra! e
    exact hq (MvPolynomial.ext q 0 (fun m => (e m).trans (coeff_zero m).symm))
  let s := (q.support ∪ R.support).erase m
  have he := Pencil.coefficient_relation hq h m s (Finset.notMem_erase _ _)
    q R (mul_comm q R)
    (fun n hn hns => by
      by_contra hne
      exact hns (Finset.mem_erase.mpr ⟨hn, Finset.mem_union_left _ (mem_support_iff.mpr hne)⟩))
    (fun n hn hns => by
      by_contra hne
      exact hns (Finset.mem_erase.mpr ⟨hn, Finset.mem_union_right _ (mem_support_iff.mpr hne)⟩))
  apply hi (coeff m R / coeff m q)
  apply mul_right_cancel₀ (C_ne_zero.mpr hm)
  rw [← he, mul_right_comm (C _) q, ← map_mul, div_mul_cancel₀ _ hm, mul_comm]

namespace Pencil

/-- Assign each bad parameter a divisor of a fixed nonzero polynomial.
If associated divisors give the same parameter, only finitely many occur. -/
private theorem finite_bad {W : Polynomial} (hw : W ≠ 0)
    (bad : ℂ → Prop) (witness : ℂ → Polynomial → Prop)
    (hex : ∀ t, bad t → ∃ D : Polynomial, D ∣ W ∧ witness t D)
    (hu : ∀ t s A B, witness t A → witness s B → Associated A B → t = s) :
    {t | bad t}.Finite := by
  classical
  letI : NormalizationMonoid Polynomial := UniqueFactorizationMonoid.normalizationMonoid
  let T := {t | bad t}
  choose D hd h using (fun t : T => hex t.val t.property)
  let U := (normalizedFactors W).powerset.toFinset
  have hn (t : T) : D t ≠ 0 := fun e => hw (zero_dvd_iff.mp (e ▸ hd t))
  have hm (t : T) : normalizedFactors (D t) ∈ U := by
    apply Multiset.mem_toFinset.mpr
    apply Multiset.mem_powerset.mpr
    exact (dvd_iff_normalizedFactors_le_normalizedFactors (hn t) hw).mp (hd t)
  let F (t : T) : U := ⟨normalizedFactors (D t), hm t⟩
  have hf : Function.Injective F := by
    intro t s e
    exact Subtype.ext (hu _ _ _ _ (h t) (h s)
      ((associated_iff_normalizedFactors_eq_normalizedFactors (hn t) (hn s)).mpr
        (congrArg Subtype.val e)))
  exact Set.finite_coe_iff.mp (Finite.of_injective F hf)

private theorem dvd_both {q R D : Polynomial} {t s : ℂ} (hne : t ≠ s)
    (ht : D ∣ q + C t * R) (hs : D ∣ q + C s * R) : D ∣ q ∧ D ∣ R := by
  have hr : D ∣ R := by
    have hd := dvd_mul_of_dvd_right (dvd_sub ht hs) (C (t - s)⁻¹)
    have h : q + C t * R - (q + C s * R) = C (t - s) * R := by
      rw [map_sub]
      ring
    rw [h, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), map_one, one_mul] at hd
    exact hd
  have hq := dvd_sub ht (dvd_mul_of_dvd_right hr (C t))
  rw [add_sub_cancel_right] at hq
  exact ⟨hq, hr⟩

private theorem dvd_wronskian {q R D : Polynomial} {t : ℂ} (i : Fin 3)
    (hd : D * D ∣ q + C t * R) : D ∣ q * pderiv i R - R * pderiv i q := by
  obtain ⟨B, hB⟩ := hd
  have he := congrArg (pderiv i) hB
  rw [map_add, pderiv_C_mul, pderiv_mul, pderiv_mul] at he
  refine ⟨D * B * pderiv i R - R * ((pderiv i D + pderiv i D) * B +
    D * pderiv i B), ?_⟩
  linear_combination pderiv i R * hB - R * he

end Pencil

/-- A repeated factor divides a fixed nonzero Wronskian. A repeated
factor shared by two pencil members would already be common to q and R. -/
theorem pencil_squarefree {q R : Polynomial} {i : Fin 3}
    (hne : q * pderiv i R - R * pderiv i q ≠ 0)
    (hs : ∀ D : Polynomial, D * D ∣ q → D * D ∣ R → IsUnit D) :
    {t : ℂ | ¬ Squarefree (q + C t * R)}.Finite := by
  apply Pencil.finite_bad hne (fun t => ¬ Squarefree (q + C t * R))
    (fun t D => D * D ∣ q + C t * R ∧ ¬ IsUnit D)
  · intro t ht
    obtain ⟨D, hd, hu⟩ : ∃ D : Polynomial, D * D ∣ q + C t * R ∧ ¬ IsUnit D := by
      by_contra! h
      exact ht h
    exact ⟨D, Pencil.dvd_wronskian i hd, hd, hu⟩
  intro t s A B ha hb hab
  by_contra h
  have hd : A * A ∣ q + C s * R := dvd_trans (mul_dvd_mul hab.dvd hab.dvd) hb.1
  obtain ⟨h₁, h₂⟩ := Pencil.dvd_both h ha.1 hd
  exact ha.2 (hs A h₁ h₂)

theorem pencil_dvd {q R W : Polynomial} (hq : q ≠ 0)
    (hi : ∀ c : ℂ, R ≠ C c * q) (hw : W ≠ 0) :
    {t : ℂ | q + C t * R ∣ W}.Finite := by
  apply Pencil.finite_bad hw (fun t => q + C t * R ∣ W)
    (fun t D => D = q + C t * R)
  · exact fun t ht => ⟨_, ht, rfl⟩
  rintro t s _ _ rfl rfl ⟨u, hu⟩
  obtain ⟨c, _, hc⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  rw [hc] at hu
  have he : C (c * t - s) * R = C (1 - c) * q := by
    rw [map_sub, map_mul, map_sub, map_one]
    linear_combination hu
  by_cases h : c * t - s = 0
  · rw [h, map_zero, zero_mul] at he
    have hzero := (mul_eq_zero.mp he.symm).resolve_right hq
    have hc1 : (1 : ℂ) = c := sub_eq_zero.mp (C_eq_zero.mp hzero)
    rw [← hc1, one_mul] at h
    exact sub_eq_zero.mp h
  exfalso
  apply hi ((c * t - s)⁻¹ * (1 - c))
  rw [map_mul, mul_assoc, ← he, ← mul_assoc, ← map_mul, inv_mul_cancel₀ h, map_one, one_mul]

theorem pencil_avoid {q R W : Polynomial} (hs : Squarefree q)
    (hi : ∀ c : ℂ, R ≠ C c * q) (hw : W ≠ 0) :
    ∃ t : ℂ, Squarefree (q + C t * R) ∧ ¬ (q + C t * R) ∣ W := by
  obtain ⟨i, he⟩ := exists_wronskian hs.ne_zero hi
  have h₁ := pencil_squarefree he (fun D hD _ => hs D hD)
  have h₂ := pencil_dvd hs.ne_zero hi hw
  obtain ⟨t, ht⟩ := (h₁.union h₂).exists_notMem
  exact ⟨t, Classical.byContradiction (fun h => ht (Or.inl h)), fun h => ht (Or.inr h)⟩

end TernarySeptic
end
