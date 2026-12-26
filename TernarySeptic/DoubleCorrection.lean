import TernarySeptic.DoubleSystem

/-!
# Removing the binary correction on an apolar double line

For a binary generator q of degree a = 2 or 3 we interpolate the
functional D ↦ ⟨F, q²D⟩ on the line. The resulting four or two
seventh powers do not change the first polar.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

noncomputable section
namespace TernarySeptic.Double
open MvPolynomial Module

private theorem sample {d : ℕ} {ι : Type} (i₀ : ι)
    (W : Submodule ℂ (Forms d)) (A : ι → Forms d →ₗ[ℂ] ℂ)
    (hz : ∀ i, W ≤ LinearMap.ker (A i))
    (sep : ∀ D : Forms d, D ∉ W → ∃ i, A i D ≠ 0)
    (n : ℕ) (S : Submodule ℂ (Forms d)) (hWS : W ≤ S)
    (hd : finrank ℂ S ≤ finrank ℂ W + n) :
    ∃ p : Fin n → ι, ∀ D ∈ S, (∀ i, A (p i) D = 0) → D ∈ W := by
  induction n generalizing S with
  | zero =>
    have he : W = S := Submodule.eq_of_le_of_finrank_le hWS hd
    exact ⟨fun _ => i₀, fun _ h _ => he.symm ▸ h⟩
  | succ n ih =>
    by_cases hSW : S ≤ W
    · exact ⟨fun _ => i₀, fun _ h _ => hSW h⟩
    obtain ⟨D, hD, hDW⟩ : ∃ D ∈ S, D ∉ W := Set.not_subset.mp hSW
    obtain ⟨i, hi⟩ := sep D hDW
    have hlt : S ⊓ LinearMap.ker (A i) < S :=
      lt_of_le_not_ge inf_le_left (fun h => hi (h hD).2)
    have hr := Submodule.finrank_lt_finrank_of_lt hlt
    obtain ⟨q, hq⟩ := ih _ (le_inf hWS (hz i)) (by omega)
    refine ⟨Fin.cons i q, ?_⟩
    intro B hB h
    exact hq B ⟨hB, h 0⟩ (fun j => h j.succ)

private theorem interpolate {L q : Polynomial} {t : ℕ}
    (hL : L.IsHomogeneous 1) (hp : Prime L) (hn : ¬ L ∣ q) (ht : t = 1 ∨ t = 3)
    (K : Forms t →ₗ[ℂ] ℂ) (hK : multiples L t ≤ LinearMap.ker K) :
    ∃ (p : Fin (t+1) → Fin 3 → ℂ) (c : Fin (t+1) → ℂ),
      (∀ i, eval (p i) L = 0) ∧ ∀ D : Forms t,
        K D = ∑ i, c i * eval (p i) (q * q * D.val) := by
  let P := {x : Fin 3 → ℂ // eval x L = 0}
  let A := fun x : P => eval x.val (q * q) • pointEval t x.val
  have hA (x : P) (D : Forms t) : A x D = eval x.val (q * q * D.val) := by
    rw [map_mul]
    rfl
  have hz (x : P) : multiples L t ≤ LinearMap.ker (A x) := by
    intro D hD
    obtain ⟨B, hB⟩ : L ∣ D.val := hD
    rw [LinearMap.mem_ker, hA, hB]
    simp [x.property]
  have sep (D : Forms t) (hD : D ∉ multiples L t) : ∃ x, A x D ≠ 0 := by
    by_contra! h
    have hd : L ∣ q * q * D.val := by
      apply dvd_of_vanishes_on_reduced hp.squarefree
      intro x hx
      exact (hA ⟨x,hx⟩ D).symm.trans (h ⟨x,hx⟩)
    exact hD ((hp.dvd_or_dvd hd).resolve_left (fun he => (hp.dvd_or_dvd he).elim hn hn))
  have hex : ∃ x : Fin 3 → ℂ, eval x L = 0 := by
    by_contra! h
    exact hn (dvd_of_vanishes_on_reduced hp.squarefree (fun x hx => (h x hx).elim))
  obtain ⟨x, hx⟩ := hex
  obtain ⟨p, h⟩ := sample (⟨x,hx⟩ : P) (multiples L t) A hz sep (t+1) ⊤ le_top (by
    rw [finrank_top, finrank_forms, dim_multiples hL hp.ne_zero t (by omega)]
    rcases ht with rfl | rfl <;> decide)
  have hs : K ∈ Submodule.span ℂ (Set.range (fun i => A (p i))) := by
    apply mem_span_of_iInf_ker_le_ker
    intro D hD
    exact hK (h D Submodule.mem_top (fun i => (Submodule.mem_iInf _).mp hD i))
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hs
  refine ⟨fun i => (p i).val, c, fun i => (p i).property, ?_⟩
  intro D
  have he := LinearMap.congr_fun hc D
  rw [LinearMap.coeFn_sum, Finset.sum_apply] at he
  simpa only [LinearMap.smul_apply, smul_eq_mul, hA] using he.symm

/-- The correction lives on the double line and kills the obstruction to
lifting the smaller binary equation. -/
theorem correction {F L q : Polynomial} {a : ℕ} (hF : Septic F)
    (hL : L.IsHomogeneous 1) (hp : Prime L) (ha : 2 ≤ a) (ha' : a ≤ 3)
    (hq : kills (polar F L) a q) (hn : ¬ L ∣ q) :
    ∃ G : Polynomial, Septic G ∧ RankLE (F - G) (8-2*a) ∧
      (∀ D : Polynomial, D.IsHomogeneous 6 → polar G L D = polar F L D) ∧
      ∀ B : Polynomial, B.IsHomogeneous (7-2*a) → pairing G (q*q*B) = 0 := by
  let t := 7-2*a
  have ht : t = 1 ∨ t = 3 := by omega
  let K := contraction (pairing F) (a+a) t (⟨q*q, hq.1.mul hq.1⟩ : Forms (a+a))
  have hK : multiples L t ≤ LinearMap.ker K := by
    intro D hD
    obtain ⟨T, hT, he⟩ := divide_line hL (by omega : 1 ≤ t)
      (show D.val.IsHomogeneous t from D.property) hD
    change pairing F (q*q*D.val) = 0
    have hqT := hq.1.mul hT
    rw [show a + (t-1) = 6-a by omega] at hqT
    rw [he, show q*q*(L*T) = L*(q*(q*T)) by ring]
    exact hq.2 _ hqT
  obtain ⟨p, c, hpL, hc⟩ := interpolate hL hp hn ht K hK
  let J := ∑ i, C (c i) * linearForm (p i) ^ 7
  have hJ : Septic J := IsHomogeneous.sum _ _ _ (fun i _ =>
    IsHomogeneous.C_mul (seventh_power_septic (p i)) (c i))
  have hj (D : Polynomial) (hD : D.IsHomogeneous 7) :
      pairing J D = ∑ i, c i * eval (p i) D := by
    simp only [J, ← MvPolynomial.smul_eq_C_mul, map_sum, map_smul,
      LinearMap.coeFn_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      pairing_power _ hD]
  refine ⟨F-J, IsHomogeneous.sub hF hJ, ?_, ?_, ?_⟩
  · rw [sub_sub_cancel, show 8-2*a = t+1 by omega]
    exact ⟨c, p, rfl⟩
  · intro D hD
    rw [polar_apply, polar_apply, map_sub, LinearMap.sub_apply, hj _ (hL.mul hD)]
    simp [hpL]
  · intro B hB
    have hd := (hq.1.mul hq.1).mul hB
    rw [show a+a+(7-2*a) = 7 by omega] at hd
    rw [map_sub, LinearMap.sub_apply, hj _ hd, sub_eq_zero]
    exact hc ⟨B,hB⟩

end TernarySeptic.Double
end
