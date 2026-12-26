import TernarySeptic.Minimal
import TernarySeptic.Polar
import TernarySeptic.Parameter
import TernarySeptic.Transverse

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace TernarySeptic
open MvPolynomial UniqueFactorizationMonoid

theorem coprime_of_transverse {q r : Polynomial} (hn : q ≠ 0)
    (ht : ∀ p : Fin 3 → ℂ, p ≠ 0 → eval p q = 0 → eval p r = 0 →
      ∃ i j : Fin 3, eval p (pderiv i q * pderiv j r - pderiv j q * pderiv i r) ≠ 0) :
    IsRelPrime q r := by
  apply (isRelPrime_iff_no_prime_factors hn).mpr
  rintro f ⟨U, rfl⟩ ⟨V, rfl⟩ hf
  obtain ⟨p, hp, hx⟩ := exists_point_avoiding_rays hf {0}
  have hne : p ≠ 0 := by
    intro e
    exact hx 0 (Finset.mem_singleton_self _) 1 (by rw [e, one_smul])
  obtain ⟨i, j, hij⟩ := ht p hne (by rw [map_mul, hp, zero_mul]) (by rw [map_mul, hp, zero_mul])
  apply hij
  simp only [pderiv_mul, map_sub, map_add, map_mul, hp, zero_mul, add_zero]
  ring

/-- A base-point-free affine linear family admits a transverse section of
a reduced plane curve, with one additional nonvanishing condition. -/
theorem section_choice (a b : ℕ) (ha : 1 ≤ a) : SectionChoice a b := by
  classical
  intro q S p hq hs hhom haff hfree
  obtain ⟨A, haS, hcop⟩ := affine_coprime hs.ne_zero haff hfree
  have han : A ≠ 0 := by
    intro h
    have hu := hcop (dvd_refl q) (h.symm ▸ dvd_zero q)
    have he := (isUnit_iff_totalDegree_of_isReduced.mp hu).2
    rw [hq.totalDegree hs.ne_zero] at he
    omega
  obtain ⟨u, hu, hsing⟩ := finite_projective_singular ha hq hs
  obtain ⟨v, hv, hinter⟩ := finite_projective_intersection hq (hhom A haS) hs.ne_zero han hcop
  let y := if p = 0 then (1 : Fin 3 → ℂ) else p
  have hy : y ≠ 0 := by
    unfold y
    split
    · exact one_ne_zero
    · assumption
  let w := insert y (u ∪ v)
  have hw : ∀ x ∈ w, x ≠ 0 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact hy
    rcases Finset.mem_union.mp h with h | h
    · exact hu x h
    · exact (hv x h).1
  obtain ⟨B, hbS, hB⟩ := affine_avoid haff ⟨A, haS⟩ w (fun x hx => hfree x (hw x hx))
  obtain ⟨t, ht, htrans⟩ := choose_parameter q A B w hB
  let R := A + C t * (B - A)
  have hR : R ∈ S := haff A haS B hbS t
  have hRy : eval y R ≠ 0 := ht y (Finset.mem_insert_self _ _)
  have htr : ∀ x : Fin 3 → ℂ, x ≠ 0 → eval x q = 0 → eval x R = 0 →
      ∃ i j : Fin 3, eval x (pderiv i q * pderiv j R - pderiv j q * pderiv i R) ≠ 0 := by
    intro x hx hxq hxr
    apply htrans x hxq hxr
    · by_contra! hh
      obtain ⟨z, hz, c, hc, rfl⟩ := hsing x hx hxq hh
      rw [eval_smul_of_homogeneous (hhom R hR)] at hxr
      exact mul_ne_zero (pow_ne_zero _ hc)
        (ht z (Finset.mem_insert_of_mem (Finset.mem_union_left _ hz))) hxr
    · intro hxa
      obtain ⟨z, hz, c, hc, rfl⟩ := hinter x hx hxq hxa
      rw [eval_smul_of_homogeneous (hhom B hbS)]
      exact mul_ne_zero (pow_ne_zero _ hc)
        (hB z (Finset.mem_insert_of_mem (Finset.mem_union_right _ hz)))
  have hrel := coprime_of_transverse hs.ne_zero htr
  refine ⟨R, hR, ?_, hrel, radical_of_transverse hq (hhom R hR) hrel htr, ?_⟩
  · intro h
    rw [h, map_zero] at hRy
    exact hRy rfl
  · intro hp
    simpa only [y, if_neg hp] using hRy

theorem reduced_minimal_seventeen {F q : Polynomial} {k : ℕ} (hk : k ≤ 3)
    (hF : Septic F) (hq : Apolar F (k + 1) q) (hs : Squarefree q)
    (hmin : ∀ D : Polynomial, Apolar F k D → D = 0) :
    RankLE F 17 := by
  apply rankLE_mono (minimal_reduced_bound hk hF hq hs hmin (section_choice _ _ (by omega)))
  interval_cases k <;> decide

end TernarySeptic
end
