import TernarySeptic.Triple

/-!
# The simple component of an apolar cubic with a doubled line

A value lift divisible by the simple component gives a new quartic
multiple of the product of the two components. Width at least two
then forces every quartic divisible by the simple component to be
divisible by the doubled component at least once.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

noncomputable section
namespace TernarySeptic.Mixed
open MvPolynomial Module Double OnePower Triple

private theorem linear_nonmultiple {P D : Polynomial} (hP : P.IsHomogeneous 1)
    (hp : Prime P) (hd : D.IsHomogeneous 1) (h : P * P ∣ D) : D = 0 := by
  by_contra hn
  obtain ⟨U, rfl⟩ := h
  have hu := hd.totalDegree hn
  rw [totalDegree_mul_of_isDomain (mul_ne_zero hp.ne_zero hp.ne_zero)
    (mul_ne_zero_iff.mp hn).2, totalDegree_mul_of_isDomain hp.ne_zero hp.ne_zero,
    hP.totalDegree hp.ne_zero] at hu
  omega

private theorem lift_multiple {F P L E : Polynomial} {p : Point}
    (hr : middleRank F = 9) (hP : P.IsHomogeneous 1) (hp : Prime P)
    (hl : Prime L) (hq : Apolar F 3 (P * P * L)) (hw : Wide F L)
    (_hn : p ≠ 0) (he : Lifts F 3 E p) (hd : L ∣ E) : P ∣ E := by
  by_contra h
  let T := times _ hq.1
  let B := times E he.1
  let f := (pointEval 1 p).comp (LinearMap.snd ℂ (Forms 1) (Forms 1))
  let M := T.coprod B
  have hq0 := mul_ne_zero (mul_ne_zero hp.ne_zero hp.ne_zero) hl.ne_zero
  have hi : Function.Injective M := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨U,V⟩ hh
    have heq : P * P * L * U.val + E * V.val = 0 := congrArg Subtype.val hh
    have hdv : P * P ∣ E * V.val := by
      rw [eq_neg_of_add_eq_zero_right heq]
      exact dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    have hcop : IsRelPrime (P * P) E := by
      rw [← sq]
      exact (hp.irreducible.isRelPrime_iff_not_dvd.mpr h).pow_left
    have hv := linear_nonmultiple hP hp (show V.val.IsHomogeneous 1 from V.property)
      (hcop.dvd_of_dvd_mul_left hdv)
    rw [hv, mul_zero, add_zero] at heq
    exact Prod.ext (Subtype.ext ((mul_eq_zero.mp heq).resolve_left hq0)) (Subtype.ext hv)
  let N := M.comp (LinearMap.ker f).subtype
  have hni : Function.Injective N := by
    intro U V e
    exact Subtype.ext (hi e)
  have hle : LinearMap.range N ≤ W F ⊓ multiples L 4 := by
    rintro _ ⟨⟨⟨U,V⟩,hz⟩,rfl⟩
    have ha : Apolar F 4 (P * P * L * U.val) := by
      refine ⟨hq.1.mul (show U.val.IsHomogeneous 1 from U.property), ?_⟩
      intro D hD
      rw [mul_assoc]
      exact hq.2 _ ((show U.val.IsHomogeneous 1 from U.property).mul hD)
    have hb := lift_kills he (show V.val.IsHomogeneous 1 from V.property)
      (show eval p V.val = 0 from hz)
    exact ⟨Submodule.add_mem _ (apolar_mem ha) (apolar_mem hb),
      dvd_add (dvd_mul_of_dvd_left (dvd_mul_left L (P*P)) _) (dvd_mul_of_dvd_left hd _)⟩
  have hdim := (Submodule.finrank_mono hle).trans (wide_dim hr hl hw)
  rw [LinearMap.finrank_range_of_inj hni] at hdim
  have ht := f.finrank_range_add_finrank_ker
  have ht' := (LinearMap.range f).finrank_le
  rw [finrank_prod, finrank_forms] at ht
  rw [Module.finrank_self] at ht'
  norm_num [Nat.choose] at ht
  omega

theorem extra_relation {F P L E : Polynomial} {p : Point}
    (hr : middleRank F = 9) (hP : P.IsHomogeneous 1) (hp : Prime P)
    (hL : L.IsHomogeneous 1) (hl : Prime L) (hn : ¬ P ∣ L)
    (hq : Apolar F 3 (P * P * L)) (hw : Wide F L)
    (hp0 : p ≠ 0) (he : Lifts F 3 E p) (hd : L ∣ E) :
    ∃ A : Polynomial, A.IsHomogeneous 2 ∧ ¬ P ∣ A ∧ Apolar F 4 (P * L * A) := by
  have hdiv := lift_multiple hr hP hp hl hq hw hp0 he hd
  obtain ⟨U,hU,rfl⟩ := divide_line hL (by decide) he.1 hd
  obtain ⟨S,hS,rfl⟩ := divide_line hP (by decide) hU ((hp.dvd_or_dvd hdiv).resolve_left hn)
  have hns : ¬ P ∣ S := by
    intro h
    obtain ⟨V,hV,rfl⟩ := divide_line hP (by decide) hS h
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hp0
    change p k ≠ 0 at hk
    have hh := he.2 _ (isHomogeneous_X_pow k 4)
    rw [show L * (P * (P * V)) * X k ^ 4 = P * P * L * (V * X k^4) by ring,
      hq.2 _ (hV.mul (isHomogeneous_X_pow k 4)), map_pow, eval_X] at hh
    exact pow_ne_zero _ hk hh.symm
  obtain ⟨M,hM,hz,hnd⟩ := exists_line_not_dvd hp p
  refine ⟨S*M,hS.mul hM,fun h => (hp.dvd_or_dvd h).elim hns hnd, ?_⟩
  rw [show P * L * (S * M) = L * (P * S) * M by ring]
  exact lift_kills he hM hz

theorem all_mixed {F P L A : Polynomial} (hr : middleRank F = 9)
    (hp : Prime P) (hl : Prime L) (hq : Apolar F 3 (P * P * L))
    (hw : Wide F L) (ha : Apolar F 4 (P * L * A)) (hn : ¬ P ∣ A) :
    ∀ B, Apolar F 4 B → L ∣ B → P ∣ B := by
  let T := times _ hq.1
  let V := W F ⊓ multiples (P * L) 4
  let Z := W F ⊓ multiples L 4
  have hi : Function.Injective T := by
    intro D E he
    exact Subtype.ext (mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hp.ne_zero hp.ne_zero)
      hl.ne_zero) (congrArg Subtype.val he))
  have ht : LinearMap.range T ≤ V := by
    rintro _ ⟨D, rfl⟩
    have hd : Apolar F 4 (P * P * L * D.val) := by
      refine ⟨hq.1.mul (show D.val.IsHomogeneous 1 from D.property), ?_⟩
      intro E he
      rw [mul_assoc]
      exact hq.2 _ ((show D.val.IsHomogeneous 1 from D.property).mul he)
    exact ⟨apolar_mem hd, ⟨P*D.val, show P * P * L * D.val = P * L * (P*D.val) by ring⟩⟩
  have hx : (⟨P * L * A, ha.1⟩ : Forms 4) ∉ LinearMap.range T := by
    rintro ⟨D, he⟩
    have e : P * P * L * D.val = P * L * A := congrArg Subtype.val he
    rw [show P * P * L * D.val = P * L * (P*D.val) by ring] at e
    exact hn ⟨D.val, (mul_left_cancel₀ (mul_ne_zero hp.ne_zero hl.ne_zero) e).symm⟩
  have hd := strict_dim ht ⟨apolar_mem ha, dvd_mul_right _ _⟩ hx
  rw [LinearMap.finrank_range_of_inj hi, finrank_forms] at hd
  have hv : V ≤ Z := fun _ h => ⟨h.1, (dvd_mul_left L P).trans h.2⟩
  have he : V = Z := by
    apply Submodule.eq_of_le_of_finrank_le hv
    have hz : finrank ℂ Z ≤ 4 := wide_dim hr hl hw
    change 3 < finrank ℂ V at hd
    omega
  intro B hb hdiv
  have hm : (⟨B, hb.1⟩ : Forms 4) ∈ Z := ⟨apolar_mem hb, hdiv⟩
  rw [← he] at hm
  exact (dvd_mul_right P L).trans hm.2

end TernarySeptic.Mixed
end
