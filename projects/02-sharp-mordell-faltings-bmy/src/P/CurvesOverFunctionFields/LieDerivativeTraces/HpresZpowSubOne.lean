import P.CurvesOverFunctionFields.LieDerivativeTraces.ArithmeticConditionCondition

namespace Arithmetic.FunctionFieldCurves.LieDerivativeTraces

open scoped Classical

namespace OneDivNeZeroHpresTheory

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

theorem hvImpl (X : Frame k F) (f h : F) : valuationIdentity_11 X f h = f * X.D h := rfl

theorem valueEqZero_412 (P : PlaceImpl k F) (z : F) {i : ℤ} {f : F} (h : i < P.valuationIdentity f) : P.aevalEqZero_4 z i f = 0 := by
  unfold PlaceImpl.aevalEqZero_4; rw [if_pos h]

theorem powIdentity_184 (a : Derivation ℤ F F) {u : F} (hu : u ≠ 0) (n : ℤ) :
    a (u ^ n) = n * u ^ n * (a u / u) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [zpow_add_one₀ hu, a.leibniz, ih, smul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
    ring
  | pred m ih =>
    rw [zpow_sub_one₀ hu, a.leibniz, ih, a.leibniz_inv, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
    ring

theorem algebraMapMapIntCast (hC : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) (n : ℤ) : P.oneLeFinrank 0 (n : F) := by
  have := P.algebraMapInProof_4 hC.ratFunc (n : k)
  rwa [map_intCast] at this

end OneDivNeZeroHpresTheory

open OneDivNeZeroHpresTheory in
theorem unfoldVAddPlace : EndConditionCondition_3 := by
  intro hC co la k F _ _ _ _ X d a ha
  have hM := hC.unfoldVAdd; have hA := hC.addValuationWithTop
  refine ⟨?_, fun P z hz => ?_⟩
  · let Z : F → Finset (PlaceImpl k F) := fun f => if hf : f = 0 then ∅ else (hC.ratFunc_4 k F f hf).toFinset
    have hZImpl : ∀ f P, P ∉ Z f → P.oneLeFinrank 0 f := by
      intro f P hP
      by_cases hf : f = 0
      · exact Or.inl hf
      · right
        simp only [Z, dif_neg hf, Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] at hP
        omega
    let D := X.K.support ∪ Z X.x ∪ Z (a X.x)
    refine ⟨D, D.sup fun P => (1 - P.valuationIdentity (a P.aevalIff_4)).toNat, fun P hP => ⟨P.evalIdentity_6 hC.ratFunc_3, ?_⟩,
      fun P hP => ?_⟩
    · by_cases h0 : a P.aevalIff_4 = 0
      · exact Or.inl h0
      · right
        beta_reduce
        have : (1 - P.valuationIdentity (a P.aevalIff_4)).toNat ≤ D.sup fun P => (1 - P.valuationIdentity (a P.aevalIff_4)).toNat :=
          Finset.le_sup (f := fun P : PlaceImpl k F => (1 - P.valuationIdentity (a P.aevalIff_4)).toNat) hP
        omega
    · simp only [D, Finset.mem_union, not_or] at hP
      obtain ⟨⟨hK0, hx⟩, hax⟩ := hP
      have hKP : X.K P = 0 := by simpa using hK0
      have hx0 := hZImpl _ _ hx
      have hHpres_4 := hZImpl _ _ hax
      obtain ⟨t, htd⟩ : ∃ t, t = X.x - algebraMap k F (P.val X.x) := ⟨_, rfl⟩
      have ht1Impl : P.oneLeFinrank 1 t := htd ▸ P.algebraMapInProof_8 hC.ratFunc_2 hx0
      have hDt : X.D t = 1 := by rw [htd, map_sub, X.hD, X.D.map_algebraMap, sub_zero]
      have ht0Impl : t ≠ 0 := by intro h; rw [h, X.D.map_zero] at hDt; exact zero_ne_one hDt
      have hz := P.evalIdentity_6 hC.ratFunc_3
      obtain ⟨c1, c2, c3Impl, ofNatCond, ofNatCond_2, dvdRflAlg, dvdRflMk, htFinrankBound, mkHu, valuePosOneNeZero⟩ := co k F X P P.aevalIff_4 hz
      obtain ⟨hDz, hValuationIdentity_8⟩ := X.valuationIdentityDistinct hC.ratFunc hC.frameCondition hC.derivationCondition hC.ratFunc_9 P hz
      have hm : P.valuationIdentity t = 1 := by
        have hgeImpl : P.oneLeFinrank (P.valuationIdentity t - 1) (X.D t / X.D P.aevalIff_4) := by
          rw [ofNatCond_2]; intro l hl; rw [dvdRflAlg, valueEqZero_412 P _ (show l + 1 < P.valuationIdentity t by omega), mul_zero]
        rw [hDt, P.valuationIdentityIff (one_div_ne_zero hDz), one_div, P.orderIdentity hM hDz] at hgeImpl
        have := (P.valuationIdentityIff ht0Impl).mp ht1Impl
        omega
      have hat : a t ∈ P.R := by
        rw [hC.placeCondition_2 k F P]
        have : a t = a X.x - algebraMap k F (d (P.val X.x)) := by rw [htd, map_sub, ha]
        rw [this]; exact P.subEqAddNeg hM hA hHpres_4 (P.algebraMapInProof_4 hC.ratFunc _)
      have hpres := ((hC.ratFunc_11 k F P t a d hm ha).1).mpr hat
      rw [← hC.placeCondition_2 k F P]
      exact hpres _ ((hC.placeCondition_2 k F P _).mpr (Or.inr (by rw [hz]; norm_num)))
  obtain ⟨c1, c2, c3Impl, ofNatCond, ofNatCond_2, dvdRflAlg, dvdRflMk, htFinrankBound, mkHu, valuePosOneNeZero⟩ := co k F X P z hz
  obtain ⟨hDz, hK⟩ := X.valuationIdentityDistinct hC.ratFunc hC.frameCondition hC.derivationCondition hC.ratFunc_9 P hz
  have logLeMul := ((la k F X).2.2.2 d a ha).2
  have shift : ∀ N : ℕ, P.oneLeFinrank (1 - N) (a z) → ∀ i h, P.oneLeFinrank i h → P.oneLeFinrank (i - N) (a h) := by
    intro N hN i h hh
    rw [ofNatCond_2]; intro l hl
    rw [(hC.ratFunc_11 k F P z a d hz ha).2 h l, (ofNatCond_2 i h).mp hh l (by omega), map_zero, zero_add]
    apply Finset.sum_eq_zero
    intro j hj
    by_cases hj' : j < 1 - N
    · rw [(ofNatCond_2 _ _).mp hN j hj', zero_mul, zero_mul]
    · rw [(ofNatCond_2 i h).mp hh (l - j + 1) (by omega), mul_zero]
  have hLieSubEqPow : ∀ n h, lieSub X n a h = X.D z ^ n * a (h / X.D z ^ n) + n * (X.D (a z) / X.D z) * h := by
    intro n h
    have e := logLeMul n z h hDz
    have hw : X.D z ^ n ≠ 0 := zpow_ne_zero _ hDz
    have h1 : lieSub X n a h = X.D z ^ n * (lieSub X n a h / X.D z ^ n) := by field_simp
    have e2 : X.D z ^ n * (h / X.D z ^ n) = h := by field_simp
    rw [h1, e, mul_add, mul_left_comm, e2]
  have hExpEqLeCeil_2 : ∀ n : ℤ, P.oneLeFinrank (-(n * X.K P)) (X.D z ^ n) := fun n =>
    Or.inr (le_of_eq (by rw [P.valuationIdentityIdentity hM hDz, hK]; ring))
  refine ⟨fun N hN i h hh => ⟨shift N hN i h hh, fun n => ?_⟩, fun h0 h => ⟨fun hh => ?_, fun n hh => ?_⟩, ?_, ?_⟩
  · have hDistStrictBound : P.oneLeFinrank (-N) (X.D (a z) / X.D z) := by
      rw [ofNatCond_2]; intro l hl; rw [dvdRflAlg, (ofNatCond_2 _ _).mp hN _ (by omega), mul_zero]
    have hg : P.oneLeFinrank (i + n * X.K P) (h / X.D z ^ n) := (mkHu n (i + n * X.K P) h).mp (by simpa using hh)
    have t1 := P.algebraMapInProof_3 hM (hExpEqLeCeil_2 n) (shift N hN _ _ hg)
    have t2 := P.algebraMapInProof_3 hM (P.algebraMapInProof_3 hM (algebraMapMapIntCast hC P n) hDistStrictBound) hh
    rw [hLieSubEqPow]
    exact hA k F P _ _ _ (P.leTransInProof (by omega) t1) (P.leTransInProof (by omega) t2)
  · have hp := ((hC.ratFunc_11 k F P z a d hz ha).1).mpr ((hC.placeCondition_2 k F P _).mpr h0)
    exact (hC.placeCondition_2 k F P _).mp (hp h ((hC.placeCondition_2 k F P _).mpr hh))
  · have hp := ((hC.ratFunc_11 k F P z a d hz ha).1).mpr ((hC.placeCondition_2 k F P _).mpr h0)
    have hDistStrictBound : P.oneLeFinrank 0 (X.D (a z) / X.D z) := by
      rw [ofNatCond_2]; intro l hl; rw [dvdRflAlg]
      by_cases h1 : l + 1 < 0
      · rw [(ofNatCond_2 _ _).mp h0 _ h1, mul_zero]
      · have : l + 1 = 0 := by omega
        rw [this]; simp
    have hg : P.oneLeFinrank 0 (h / X.D z ^ n) := (mkHu n 0 h).mp (by simpa using hh)
    have hagImpl : P.oneLeFinrank 0 (a (h / X.D z ^ n)) := (hC.placeCondition_2 k F P _).mp (hp _ ((hC.placeCondition_2 k F P _).mpr hg))
    have := (mkHu n 0 (lieSub X n a h)).mpr (by
      rw [logLeMul n z h hDz]
      exact hA k F P 0 _ _ hagImpl (by simpa using P.algebraMapInProof_3 hM (P.algebraMapInProof_3 hM (algebraMapMapIntCast hC P n) hDistStrictBound) hg))
    simpa using this
  · intro z' hz'
    obtain ⟨hMulIdentity_56, hK'⟩ := X.valuationIdentityDistinct hC.ratFunc hC.frameCondition hC.derivationCondition hC.ratFunc_9 P hz'
    let a' : Derivation ℤ F F := a - valuationIdentity_11 X (a z / X.D z)
    have hl' : ∀ c : k, a' (algebraMap k F c) = algebraMap k F (d c) := fun c => by
      simp only [a', Derivation.sub_apply, hvImpl, X.D.map_algebraMap, mul_zero, sub_zero]; exact ha c
    have hDerivationIdentity_3 : a' z = 0 := by simp only [a', Derivation.sub_apply, hvImpl]; field_simp; ring
    have hp := ((hC.ratFunc_11 k F P z a' d hz hl').1).mpr (by rw [hDerivationIdentity_3]; exact P.R.zero_mem)
    have h1 : P.oneLeFinrank 0 (a' z') := (hC.placeCondition_2 k F P _).mp (hp _ ((hC.placeCondition_2 k F P _).mpr (Or.inr (by rw [hz']; norm_num))))
    have h2 : P.oneLeFinrank (X.K P) (X.D z')⁻¹ := Or.inr (le_of_eq (by rw [P.orderIdentity hM hMulIdentity_56, hK']))
    have e : a z' / X.D z' - a z / X.D z = a' z' * (X.D z')⁻¹ := by
      simp only [a', Derivation.sub_apply, hvImpl]; field_simp
    rw [e]; simpa using P.algebraMapInProof_3 hM h1 h2
  · intro n j l
    have z0 : z ≠ 0 := by rintro rfl; rw [P.valuationEqWithZero] at hz; exact absurd hz (by norm_num)
    have hw : X.D z ^ n ≠ 0 := zpow_ne_zero _ hDz
    have e1 : lieSub X n a (z ^ l * X.D z ^ n) / X.D z ^ n =
        (l : k) • (z ^ (l - 1) * a z) + (n : k) • (z ^ l * (X.D (a z) / X.D z)) := by
      rw [logLeMul n z _ hDz, mul_div_cancel_right₀ _ hw, powIdentity_184 a z0 l, zpow_sub_one₀ z0]
      simp only [Algebra.smul_def, map_intCast]
      field_simp
    unfold prodGt
    rw [e1, c1, c2, c2, c3Impl, c3Impl, dvdRflAlg]
    have e2 : j - (l - 1) = j - l + 1 := by ring
    rw [e2]
    push_cast
    ring
