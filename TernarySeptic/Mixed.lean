import TernarySeptic.MixedKernel
import TernarySeptic.MixedExtra
import TernarySeptic.MixedBinary
import TernarySeptic.CubicPencil

/-!
# Middle rank nine with two distinct cubic components

Try one power on the simple component L. If a value lift is divisible
by L, obtain a quadratic A with PLA apolar and P not dividing A. The
binary quadratic obtained by contracting by LA² has rank two. Its two
powers lift to a chord for the original septic via the relations of PL.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

noncomputable section
namespace TernarySeptic.Mixed
open MvPolynomial Module Double OnePower

private theorem nondegenerate {F P L A : Polynomial}
    (hr : middleRank F = 9) (hP : P.IsHomogeneous 1) (hp : Prime P)
    (hL : L.IsHomogeneous 1) (hl : Prime L) (hn : ¬ P ∣ L)
    (hq : Apolar F 3 (P * P * L)) (hw : Wide F L)
    (hA : A.IsHomogeneous 2) (hnd : ¬ P ∣ A) (ha : Apolar F 4 (P*L*A))
    (hr2 : 2 ≤ finrank ℂ (LinearMap.range (contraction (polar F (P*L)) 1 4)))
    (D : Polynomial) (hD : D.IsHomogeneous 1)
    (hd : ∀ T : Polynomial, T.IsHomogeneous 1 → polar F (L*A*A) (D*T) = 0) :
    P ∣ D := by
  let f := polar F (L*A*D)
  have hx (U : Polynomial) (hu : U.IsHomogeneous 2) : f (P*U) = 0 := by
    change pairing F (L*A*D*(P*U)) = 0
    rw [show L*A*D*(P*U) = P*L*A*(D*U) by ring, ha.2 _ (hD.mul hu)]
  have hy (V : Polynomial) (hv : V.IsHomogeneous 1) : f (A*V) = 0 := by
    change pairing F (L*A*D*(A*V)) = 0
    rw [show L*A*D*(A*V) = L*A*A*(D*V) by ring]
    exact hd V hv
  obtain ⟨B,hB,hb⟩ := extend (d := 1) hP hp hA hnd hq ha hr2 (by decide) f hx hy
  have hmix : Apolar F 4 (L*A*D - P*L*B) := by
    refine ⟨((hL.mul hA).mul hD).sub ((hP.mul hL).mul hB), ?_⟩
    intro T hT
    rw [sub_mul, map_sub, hb T hT]
    exact sub_self _
  have hdiv : L ∣ L*A*D - P*L*B := dvd_sub
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hh := all_mixed hr hp hl hq hw ha hnd _ hmix hdiv
  have hpa : P ∣ L*A*D := (dvd_sub_left
    (dvd_mul_of_dvd_left (dvd_mul_right P L) B)).mp hh
  exact (hp.dvd_or_dvd hpa).resolve_left (fun h => (hp.dvd_or_dvd h).elim hn hnd)

private theorem no_common {P L R : Polynomial} (hp : Prime P)
    (hL : L.IsHomogeneous 1) (hl : Prime L) (hn : ¬ P ∣ R) :
    NoCommonQuadric (P * P * L) R := by
  intro U hu hd hr
  have hc : IsRelPrime (P * P) R := by
    rw [← sq]
    exact (hp.irreducible.isRelPrime_iff_not_dvd.mpr hn).pow_left
  have hu' : IsRelPrime U (P * P) := by
    intro d h1 h2
    exact hc h2 (h1.trans hr)
  obtain ⟨V,hV⟩ := hu'.dvd_of_dvd_mul_left hd
  have hn' : U*V ≠ 0 := hV ▸ hl.ne_zero
  have h := hL.totalDegree hl.ne_zero
  rw [hV, totalDegree_mul_of_isDomain (mul_ne_zero_iff.mp hn').1
    (mul_ne_zero_iff.mp hn').2, hu] at h
  omega

private theorem chord {F P L A : Polynomial} (hF : Septic F)
    (hr : middleRank F = 9) (hP : P.IsHomogeneous 1) (hp : Prime P)
    (hL : L.IsHomogeneous 1) (hl : Prime L) (hn : ¬ P ∣ L)
    (hq : Apolar F 3 (P * P * L))
    (hgen : ∀ R, Apolar F 3 R → ∃ c : ℂ, R = C c * (P * P * L))
    (hw : Wide F L) (hA : A.IsHomogeneous 2) (hnd : ¬ P ∣ A)
    (ha : Apolar F 4 (P*L*A)) : RankLE F 17 := by
  have hr2 := quintic_rank hP hp hL hl hgen
  have hg (D : Polynomial) (hD : D.IsHomogeneous 1) : polar F (L*A*A) (P*D) = 0 := by
    rw [polar_apply, show L*A*A*(P*D) = P*L*A*(A*D) by ring, ha.2 _ (hA.mul hD)]
  obtain ⟨Q,hQ,hcop⟩ := exists_coprime_apolar F hp.ne_zero 4 (by decide)
  have hW : ¬ P ∣ L*A*Q := by
    intro h
    have hd := (hp.dvd_or_dvd h).resolve_left (fun h => (hp.dvd_or_dvd h).elim hn hnd)
    exact hp.not_unit (hcop (dvd_refl P) hd)
  obtain ⟨x,y,a,b,hx,hy,hxw,hyw,ha0,he⟩ := binary_pair hP hp hg
    (nondegenerate hr hP hp hL hl hn hq hw hA hnd ha hr2) ((hL.mul hA).mul hQ.1) hW
  rw [map_mul] at hxw hyw
  obtain ⟨hxa,hxQ⟩ := mul_ne_zero_iff.mp hxw
  obtain ⟨hya,_⟩ := mul_ne_zero_iff.mp hyw
  have han (z : Fin 3 → ℂ) (hz : eval z (L*A) ≠ 0) : eval z A ≠ 0 := by
    rw [map_mul] at hz
    exact (mul_ne_zero_iff.mp hz).2
  let u := a / eval x A
  let v := b / eval y A
  let f := polar F (L*A) -
    (u • (aeval (R := ℂ) x).toLinearMap - v • (aeval (R := ℂ) y).toLinearMap)
  have hf (T : Polynomial) :
      f T = pairing F (L*A*T) - (u * eval x T - v * eval y T) := rfl
  have h1 (T : Polynomial) (hT : T.IsHomogeneous 3) : f (P*T) = 0 := by
    rw [hf, show L*A*(P*T) = P*L*A*T by ring, ha.2 T hT, map_mul (eval x),
      map_mul (eval y), hx, hy, zero_mul, zero_mul, mul_zero, mul_zero, sub_zero, sub_zero]
  have h2 (T : Polynomial) (hT : T.IsHomogeneous 2) : f (A*T) = 0 := by
    have e := he T hT
    rw [polar_apply] at e
    rw [hf, ← mul_assoc (L*A), e, map_mul (eval x), map_mul (eval y), ← mul_assoc u,
      ← mul_assoc v, show u * eval x A = a from div_mul_cancel₀ _ (han x hxa),
      show v * eval y A = b from div_mul_cancel₀ _ (han y hya), sub_self]
  obtain ⟨B,hB,hb⟩ := extend (d := 2) hP hp hA hnd hq ha hr2 (by decide) f h1 h2
  let R := L*A - P*L*B
  have hR : R.IsHomogeneous 3 := (hL.mul hA).sub ((hP.mul hL).mul hB)
  have hlift (T : Polynomial) (hT : T.IsHomogeneous 4) :
      pairing F (R*T) = u * eval x T - v * eval y T := by
    unfold R
    rw [sub_mul, map_sub, hb T hT, hf, sub_sub_cancel]
  have hrx (z : Fin 3 → ℂ) (hz : eval z P = 0) (hv : eval z (L*A) ≠ 0) :
      eval z R ≠ 0 := by
    unfold R
    rw [map_sub, map_mul (eval z) (P*L), map_mul (eval z) P, hz, zero_mul, zero_mul,
      sub_zero]
    exact hv
  have hxr := hrx x hx hxa
  have hnr : ¬ P ∣ R := by
    rintro ⟨T,ht⟩
    exact hxr (by rw [ht, map_mul, hx, zero_mul])
  have hu : u ≠ 0 := div_ne_zero ha0 (han x hxa)
  have hval : u * eval x Q = v * eval y Q := by
    apply sub_eq_zero.mp
    rw [← hlift _ hQ.1, mul_comm, hQ.2 R hR]
  have hv (z : Fin 3 → ℂ) (hz : eval z P = 0) : eval z (P*P*L) = 0 := by
    rw [map_mul, map_mul, hz, zero_mul, zero_mul]
  obtain ⟨⟨T,hT,hs⟩,hfree⟩ := cubic_pencil_of_chord hQ hxQ hu hval hq
    (mul_ne_zero (mul_ne_zero hp.ne_zero hp.ne_zero) hl.ne_zero) hgen ⟨hv x hx,hv y hy⟩
    hR hxr (hrx y hy hya) hlift (no_common hp hL hl hnr)
  have ht := base_free_bound (k := 2) (by decide) (chord_septic hF R x y u v)
    hT hs hfree (section_choice 3 5 (by decide))
  unfold chordResidual at ht
  exact rankLE_restore (rankLE_restore ht)

theorem bound {F P L : Polynomial} (hF : Septic F)
    (hr : middleRank F = 9) (hP : P.IsHomogeneous 1) (hp : Prime P)
    (hL : L.IsHomogeneous 1) (hl : Prime L) (hn : ¬ P ∣ L)
    (hq : Apolar F 3 (P * P * L))
    (hgen : ∀ R, Apolar F 3 R → ∃ c : ℂ, R = C c * (P * P * L))
    (hw : ∀ d, Prime d → d ∣ P * P * L → Wide F d) : RankLE F 17 := by
  by_contra h
  apply h
  have hk (R : Polynomial) (hR : Apolar F 3 R) : L ∣ R := by
    obtain ⟨c,rfl⟩ := hgen R hR
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  apply component_bound hF hq (mul_ne_zero (mul_ne_zero hp.ne_zero hp.ne_zero) hl.ne_zero)
    hl hk hw
  intro p hp0 hb
  obtain ⟨E,he⟩ : ∃ E, Lifts F 3 E p := (lift_iff (pairing F) 3 4 p).mpr hb
  by_cases hd : L ∣ E
  · have hw' := hw L hl (dvd_mul_left _ _)
    obtain ⟨A,hA,hnd,ha⟩ := extra_relation hr hP hp hL hl hn hq hw' hp0 he hd
    exact (h (chord hF hr hP hp hL hl hn hq hgen hw' hA hnd ha)).elim
  exact Or.inl ⟨E,he,hd⟩

end TernarySeptic.Mixed
end
