import P.EffectiveFunctionFields.SpecialisationHeights.ValuationConditionCondition
import P.EffectiveFunctionFields.SpecialisationHeights.Height
import P.EffectiveFunctionFields.SpecialisationHeights.AlgOfSizeEvalIff
import P.EffectiveFunctionFields.SpecialisationHeights.GenEqTop
import P.EffectiveFunctionFields.SpecialisationHeights.PowPos

noncomputable section

namespace Arithmetic.MilnorWood.Cone
open MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm TupleHeightInequality


section
variable {n : ℕ}

private theorem algOfSize_8 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hB, hz⟩ := hx
  exact ⟨H, hH, ⟨hB.1.trans h, hB.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem arithmeticCone_3 {g g' : ℕ} {K : Type} [Field K] [CharZero K] {z : Fin n → K} (h : g ≤ g')
    (hz : IndexMatrixCondition g z) : IndexMatrixCondition g' z := by
  obtain ⟨hi, hn, k, hk, w, hw, hgen⟩ := hz
  exact ⟨hi, hn.trans h, k, hk.trans h, w, fun l => algOfSize_8 h (hw l), hgen⟩

private theorem famInProof_37 {X : submoduleInProof_4 n} {r g g' : ℕ} {e : Fin r → X.K} (h : g ≤ g') (he : X.FamImpl g e) :
    X.FamImpl g' e := ⟨he.1.trans h, fun i => algOfSize_8 h (he.2 i)⟩

private theorem aevalIdentity_660 {σ A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (v : σ → A)
    (P : MvPolynomial σ ℤ) : f (aeval v P) = aeval (f ∘ v) P := by
  simp only [aeval_def, MvPolynomial.eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

private theorem yIdentity_57 {A C : Type} [Field A] [Field C] [CharZero C] (f : A →+* C)
    {K : IntermediateField ℚ C} (h : Set.range f = (K : Set C)) {y : C} (hy : y ∈ K) : ∃ b, f b = y := by
  have : y ∈ Set.range f := by rw [h]; exact hy
  exact this

private theorem bBound_2 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b ≤ G b := by
  have h := hG.2 b
  have : b < (b + 2) ^ (b + 2) := lt_of_lt_of_le (by omega : b < b + 2) (Nat.le_self_pow (by omega) _)
  omega

private theorem bLePow {G : ℕ → ℕ} (hG : ValuationCondition G) (k b : ℕ) : b ≤ G^[k] b := by
  induction k generalizing b with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply]; exact (bBound_2 hG b).trans (ih (G b))

private theorem powBoundInProof_6 {G : ℕ → ℕ} (hG : ValuationCondition G) {i j b : ℕ} (hij : i ≤ j) : G^[i] b ≤ G^[j] b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm, Function.iterate_add_apply]
  exact bLePow hG d _

end


theorem famPoint : LiftCondition_147 := by
  intro hzInProof_2 rpowNonneg_2 coeIInf G G' liftInProof_39 modelCondition_11 hSub finrankInProof_28 argumentInProof_2 s n Q X x logHeightInProof_12 hRootInProof_4 uniformPointsHbasisApply
  have hG := liftInProof_39.1
  obtain ⟨hQs, hCoeIInf_2, toBlocksInProof_2, injectiveAlgebraMap_26⟩ := id uniformPointsHbasisApply
  obtain ⟨hEvalGtElim, -, -, ⟨p₀, hp₀, hx₀⟩, hτ⟩ := id toBlocksInProof_2
  have hxF : X.FamImpl s x := (injectiveAlgebraMap_26 _ (logHeightInProof_12.point X.K x hEvalGtElim).1).1
  have hPolynomialGtAlgebraMap : 0 < Q.W := logHeightInProof_12.weights.1
  have hWs : Q.W ≤ s := by have := hQs.1; omega
  have hNsImpl : Q.N + 1 ≤ s := by have := hQs.1; omega
  have hns : n ≤ s := hCoeIInf_2.2.1
  obtain ⟨i, F, hi, hF0, hElimMembership_2, hCoeIInf_4⟩ := coeIInf Q n s (s * ((n + 5) * Q.E + 1)) X x logHeightInProof_12 hRootInProof_4 toBlocksInProof_2
  obtain ⟨hM0Impl, he0, hMatrixDistinct, hPowPos_7, hPowPos_8, hsum⟩ := SystemIterateTheory.powPos_12 hG (i := i) hQs hns hi hPolynomialGtAlgebraMap
  set M := (s * ((n + 5) * Q.E + 1) * Q.existsLogCard s + (n + 5) * Q.E + 1) * Q.W with hM
  set e := (s * ((n + 5) * Q.E + 1) * Q.existsLogCard s + i) * Q.W with he
  set s₁ := G^[10] s with hs₁
  have hMvPolynomialEqZero : ∀ k ≤ 10, G^[k] s ≤ s₁ := fun k hk => powBoundInProof_6 hG hk
  have hRangeEqOneLePow : Q.pow x p₀ = 1 := by simp [System.pow, hp₀, hx₀]
  let K₀ : IntermediateField ℚ X.K := ⨅ a : {a : X.K // a ≠ 0}, gen (Q.evalIff (a : X.K)⁻¹ x)
  have hGenEvalIff : ∀ y, (∀ a : X.K, a ≠ 0 → y ∈ gen (Q.evalIff a⁻¹ x)) → y ∈ K₀ := fun y hy => by
    show y ∈ (K₀ : Set X.K)
    rw [IntermediateField.coe_iInf]
    exact Set.mem_iInter.2 fun a => hy a a.2
  have hGenIdentity_11 : ∀ y ∈ K₀, ∀ a : X.K, a ≠ 0 → y ∈ gen (Q.evalIff a⁻¹ x) := fun y hy a ha => by
    have : y ∈ (K₀ : Set X.K) := hy
    rw [IntermediateField.coe_iInf] at this
    exact Set.mem_iInter.1 this ⟨a, ha⟩
  have hGenIdentity_4 : ∀ a : X.K, a ≠ 0 → ∀ p k, Q.pow x p * a ^ (k * Q.W) ∈ gen (Q.evalIff a⁻¹ x) :=
    fun a ha p k => AppendRightAppendLeftTheory.powMemGen_2 rpowNonneg_2 logHeightInProof_12 hEvalGtElim hp₀ hx₀ ha p k
  have hCoeIInf : ∀ p, Q.pow x p ∈ K₀ := fun p => hGenEvalIff _ fun a ha => by
    simpa using hGenIdentity_4 a ha p 0
  have hByIdentity_290 : ∀ l, X.τ l ∈ K₀ := fun l => by
    obtain ⟨p, hp⟩ := hτ l; rw [← hp]; exact hCoeIInf p
  obtain ⟨B, ιB, hBMemSubmoduleDep, hbasisInr⟩ := (hzInProof_2 n X).2 K₀ hByIdentity_290
  choose ofApplyExtIffEq hyBImpl using fun p => yIdentity_57 ιB hbasisInr (hCoeIInf p)
  obtain ⟨MvPolynomialSubringCondition_2, distCone⟩ := yIdentity_57 ιB hbasisInr (hGenEvalIff F fun a ha => hElimMembership_2 a ha)
  have hTB : ∀ g b, AlgOfSize g B.τ b ↔ AlgOfSize g X.τ (ιB b) := fun g b =>
    (((hzInProof_2 n X).1 B ιB hBMemSubmoduleDep).2.2.1 g b).symm
  have hAbsoluteValue : ∀ p, AlgOfSize (G s) X.τ (Q.pow x p) := WeightsNatAbsDvdNatAbsTheory.algOfSizeEmptyElim_2 modelCondition_11 hWs hxF.2
  have haS : ∀ a, AlgOfSize s X.τ a → ∀ p, AlgOfSize s₁ X.τ (Q.pow x p * a ^ e) := fun a ha p =>
    algOfSize_8 hPowPos_8 (WeightsNatAbsDvdNatAbsTheory.algOfSize_27 modelCondition_11 hWs hxF.2 ha p e)
  let dimInProof_10 : Set (EtaleCoordinates B) := {C | IndexMatrixCondition s₁ C.Y.τ ∧ C.Y.FamImpl s₁ C.t ∧ AlgOfSize s₁ C.Y.τ C.a ∧ C.a ≠ 0 ∧
    ∀ i, C.Y.ValuationSubringAlgebraMapCondition_2 C.t M (C.a * C.ι (ofApplyExtIffEq i * MvPolynomialSubringCondition_2))}
  let etaleCoordinatesDim : Set (EtaleCoordinates B) := {C | C ∈ dimInProof_10 ∧ ∀ i, C.Y.IsDivisorialValuationCondition C.t M (C.a * C.ι (ofApplyExtIffEq i * MvPolynomialSubringCondition_2))}
  have hAlgOfSize_9 : ∀ p a (r : ℕ) (t : Fin r → X.K), Q.pow x p ≠ 0 → a ≠ 0 → AlgOfSize s X.τ a →
      X.FamImpl (G s) t → (∀ O, ArithmeticCondition_2 O t → Q.BelowInProof x O a) →
      (⟨X, ιB, hBMemSubmoduleDep, r, t, Q.pow x p * a ^ e⟩ : EtaleCoordinates B) ∈ dimInProof_10 := by
    intro p a r t hp ha hasImpl ht hbel
    refine ⟨arithmeticCone_3 (hMvPolynomialEqZero 0 (by norm_num)) hCoeIInf_2, famInProof_37 (hMvPolynomialEqZero 1 (by norm_num)) ht, haS a hasImpl p,
      mul_ne_zero hp (pow_ne_zero _ ha), fun i' O hO hc => ?_⟩
    obtain ⟨u, hu⟩ := (hCoeIInf_4 p i').1 O a ha hO (hbel O hc)
    refine ⟨u, ?_⟩
    have : Q.pow x p * a ^ e * ιB (ofApplyExtIffEq i' * MvPolynomialSubringCondition_2) =
        Q.pow x p * Q.pow x i' * a ^ ((s * ((n + 5) * Q.E + 1) * Q.existsLogCard s + i) * Q.W) * F := by
      rw [map_mul, hyBImpl, distCone]; ring
    show X.Le O M _ u
    rw [this]; exact hu

  have hAlgOfSize_10 : ∀ p a (z : Fin Q.r × (Fin Q.N → X.K)) l, Q.pow x p ≠ 0 → a ≠ 0 → AlgOfSize s X.τ a →
      z ∈ Q.formsImpl x → aeval (Q.evalIff a⁻¹ z.2) (Q.δ z.1 l) ≠ 0 →
      ∃ (Y : submoduleInProof_4 n) (ι : Y.K →+* X.K) (x' z' : Fin Q.N → Y.K) (κ : B.K →+* Y.K) (hκ : κ ∘ B.τ = Y.τ) (rangeInclusionDep : Y.K),
        Q.FormsEvalIffCondition ι x a z l x' z' ∧ gen (Fin.append x' z') = ⊤ ∧ (∀ b, ι (κ b) = ιB b) ∧
        ι rangeInclusionDep = Q.pow x p * a ^ e ∧
        (⟨Y, κ, hκ, Q.N + 1, Fin.cons (aeval z' (Q.δ z.1 l))⁻¹ z', rangeInclusionDep⟩ : EtaleCoordinates B) ∈ etaleCoordinatesDim := by
    intro p a z l hp ha hasImpl hz hδ
    have hsub : ∀ y ∈ gen (Q.evalIff a⁻¹ x), y ∈ gen (Fin.append (Q.evalIff a⁻¹ x) (Q.evalIff a⁻¹ z.2)) := by
      intro y hy
      refine IntermediateField.adjoin.mono _ _ _ ?_ hy
      rintro _ ⟨q, rfl⟩
      exact ⟨Fin.castAdd _ q, Fin.append_left _ _ q⟩
    have hτ₁ : ∀ l, X.τ l ∈ gen (Fin.append (Q.evalIff a⁻¹ x) (Q.evalIff a⁻¹ z.2)) := fun l =>
      hsub _ (hGenIdentity_11 _ (hByIdentity_290 l) a ha)
    obtain ⟨Y, ι, hYMemSubmoduleDep, hElimEqBy⟩ := (hzInProof_2 n X).2 _ hτ₁
    have hMeanIdentity_3 : ∀ q, ∃ b, ι b = Q.evalIff a⁻¹ x q := fun q => yIdentity_57 ι hElimEqBy
      (IntermediateField.subset_adjoin _ _ ⟨Fin.castAdd _ q, Fin.append_left _ _ q⟩)
    have hEvalIffIdentity_6 : ∀ q, ∃ b, ι b = Q.evalIff a⁻¹ z.2 q := fun q => yIdentity_57 ι hElimEqBy
      (IntermediateField.subset_adjoin _ _ ⟨Fin.natAdd _ q, Fin.append_right _ _ q⟩)
    choose x' hx' using hMeanIdentity_3
    choose z' hz' using hEvalIffIdentity_6
    obtain ⟨rangeInclusionDep, hLeadingCoeffEqHcoef⟩ := yIdentity_57 ι hElimEqBy (hsub _ (hGenIdentity_4 a ha p (s * ((n + 5) * Q.E + 1) * Q.existsLogCard s + i)))
    obtain ⟨κ, algebraMapInProof_174⟩ := AppendRightAppendLeftTheory.existsRangeRingEquiv ιB ι (by
      rintro _ ⟨b, rfl⟩
      have : ιB b ∈ K₀ := by
        have : ιB b ∈ Set.range ιB := ⟨b, rfl⟩
        rw [hbasisInr] at this; exact this
      rw [hElimEqBy]; exact hsub _ (hGenIdentity_11 _ this a ha))
    have hκ : κ ∘ B.τ = Y.τ := funext fun l => ι.injective (by
      rw [Function.comp_apply, algebraMapInProof_174]
      exact (congrFun hBMemSubmoduleDep l).trans (congrFun hYMemSubmoduleDep l).symm)
    have hEvalIffIdentity_3 : ι ∘ x' = Q.evalIff a⁻¹ x := funext hx'
    have hEvalIffIdentity_5 : ι ∘ z' = Q.evalIff a⁻¹ z.2 := funext hz'
    have hLe_2 : ι (aeval z' (Q.δ z.1 l)) = aeval (Q.evalIff a⁻¹ z.2) (Q.δ z.1 l) := by
      rw [aevalIdentity_660, hEvalIffIdentity_5]
    have hgood : Q.FormsEvalIffCondition ι x a z l x' z' := ⟨hYMemSubmoduleDep, ha, hz, hEvalIffIdentity_3, hEvalIffIdentity_5, fun h => hδ (by rw [← hLe_2, h, map_zero])⟩
    have hTY : ∀ g b, AlgOfSize g Y.τ b ↔ AlgOfSize g X.τ (ι b) := fun g b =>
      (((hzInProof_2 n X).1 Y ι hYMemSubmoduleDep).2.2.1 g b).symm
    obtain ⟨hCoeffMemS, hSBound_5⟩ := WeightsNatAbsDvdNatAbsTheory.algOfSizeEvalIff hG modelCondition_11 logHeightInProof_12 hQs (injectiveAlgebraMap_26 z hz).1.2 hasImpl
    have hreg : ∀ i', Y.IsDivisorialValuationCondition (Fin.cons (aeval z' (Q.δ z.1 l))⁻¹ z') M (rangeInclusionDep * κ (ofApplyExtIffEq i' * MvPolynomialSubringCondition_2)) := by
      intro i'
      refine (hCoeIInf_4 p i').2 Y ι a z l x' z' _ hgood ?_
      rw [map_mul, hLeadingCoeffEqHcoef, algebraMapInProof_174, map_mul, hyBImpl, distCone, he]
      ring
    refine ⟨Y, ι, x', z', κ, hκ, rangeInclusionDep, hgood, AppendRightAppendLeftTheory.genEqTop_3 ι _ _ x' z' hElimEqBy hEvalIffIdentity_3 hEvalIffIdentity_5, algebraMapInProof_174, hLeadingCoeffEqHcoef, ⟨?_, ?_, ?_, ?_, ?_⟩, hreg⟩
    · exact arithmeticCone_3 (hMvPolynomialEqZero 1 (by norm_num)) (hSub s n Y X ι hYMemSubmoduleDep hCoeIInf_2)
    · refine ⟨hNsImpl.trans (hMvPolynomialEqZero 0 (by norm_num)), fun q => ?_⟩
      dsimp only
      refine Fin.cases ?_ (fun q => ?_) q
      · rw [Fin.cons_zero, hTY, map_inv₀, hLe_2]
        exact algOfSize_8 (hMvPolynomialEqZero 4 (by norm_num)) (hSBound_5 _ _)
      · rw [Fin.cons_succ, hTY, hz' q]
        exact algOfSize_8 (hMvPolynomialEqZero 4 (by norm_num)) (hCoeffMemS q)
    · rw [hTY, hLeadingCoeffEqHcoef]; exact haS a hasImpl p
    · intro h
      exact mul_ne_zero hp (pow_ne_zero e ha) (by rw [← hLeadingCoeffEqHcoef]; exact (congrArg ι (show rangeInclusionDep = 0 from h)).trans (map_zero ι))
    · intro i' O hO hc
      obtain ⟨u, -, hu⟩ := hreg i' O hO hc
      exact ⟨u, hu⟩

  have honeImpl : AlgOfSize s X.τ 1 := hx₀ ▸ hxF.2 p₀
  obtain ⟨l₀, hl₀⟩ := hEvalGtElim.2
  have hEvalIffEqSystem : Q.evalIff (1 : X.K)⁻¹ x = x := funext fun q => by simp [System.evalIff]
  have hNeInProof : etaleCoordinatesDim.Nonempty := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hC⟩ := hAlgOfSize_10 p₀ 1 (Q.base, x) l₀ (by rw [hRangeEqOneLePow]; exact one_ne_zero)
      one_ne_zero honeImpl (logHeightInProof_12.point X.K x hEvalGtElim).1 (by rw [hEvalIffEqSystem]; exact hl₀)
    exact ⟨_, hC⟩
  let P : SubmoduleLogEtaleCoordinatesRegData n :=
    { B := B, N := Q.N, y := ofApplyExtIffEq, m := M, log := dimInProof_10, reg := etaleCoordinatesDim
      one := ⟨p₀, ιB.injective (by rw [hyBImpl, hRangeEqOneLePow, map_one])⟩
      basis := fun l => by
        obtain ⟨p, hp⟩ := hτ l
        exact ⟨p, ιB.injective (by rw [hyBImpl, hp]; exact (congrFun hBMemSubmoduleDep l).symm)⟩
      sub := fun C hC => hC.1
      nonempty := hNeInProof
      ne := fun C hC => hC.2.2.2.1
      cover := fun O hO => by
        obtain ⟨O', hO'⟩ := ((hzInProof_2 n X).1 B ιB hBMemSubmoduleDep).2.2.2 O
        obtain ⟨a, r, c, ha0, hasImpl, -, hCoeIInf_3, hvImpl, hbel, -⟩ :=
          finrankInProof_28 s n Q X x O'.ValueGroup (fun y => O'.valuation y) logHeightInProof_12 uniformPointsHbasisApply
        refine ⟨_, hAlgOfSize_9 p₀ a r _ (by rw [hRangeEqOneLePow]; exact one_ne_zero) ha0 hasImpl hCoeIInf_3 hbel, O', ⟨fun q => ?_, fun k => ?_⟩, hO'⟩
        · have : ((q : B.K)) ∈ O.comap (RingHom.id _) := hO q
          rw [← hO'] at this
          simpa using this
        · show a / c k ∈ O'
          rw [← O'.valuation_le_one_iff, map_div₀]
          have hc : O'.valuation (c k) ≠ 0 := (Valuation.ne_zero_iff _).2 (hvImpl k).1
          exact (div_le_one₀ (zero_lt_iff.2 hc)).2 (hvImpl k).2 }
  have hLeSumOfMemIdentity : P.CardNatAbsCondition s₁ := ⟨arithmeticCone_3 (hMvPolynomialEqZero 1 (by norm_num)) (hSub s n B X ιB hBMemSubmoduleDep hCoeIInf_2),
    ⟨(Nat.le_succ _).trans (hNsImpl.trans (hMvPolynomialEqZero 0 (by norm_num))),
      fun p => (hTB _ _).2 (by rw [hyBImpl]; exact algOfSize_8 (hMvPolynomialEqZero 1 (by norm_num)) (hAbsoluteValue p))⟩,
    hPowPos_7, fun C hC => ⟨hC.1, hC.2.1, hC.2.2.1⟩⟩
  have hMapZeroDistinct_7 : MvPolynomialSubringCondition_2 ≠ 0 := fun h => hF0 (by rw [← distCone, h, map_zero])
  have hMulIdentity_434 : ∀ k, P.SmoothMatrixMembershipCondition 1 (P.y k * MvPolynomialSubringCondition_2) := fun k =>
    ⟨fun C hC => by simpa only [mul_one, pow_one] using hC.2.2.2.2 k,
      fun C hC => by simpa only [mul_one, pow_one] using hC.2 k⟩
  obtain ⟨L, F', hL0Impl, logDiscr_23, hValueEqZero_36, hCoeIInf_5, hCoeIInf_6⟩ := argumentInProof_2 s₁ n P MvPolynomialSubringCondition_2 hLeSumOfMemIdentity hMapZeroDistinct_7 hMulIdentity_434
  have frameInProof_16 : L ≤ G^[11] s := by
    have : G^[11] s = G s₁ := by rw [hs₁, ← Function.iterate_succ_apply' G 10 s]
    rw [this]; exact logDiscr_23
  refine ⟨M * L, e * L, L, ιB F', Nat.mul_pos hM0Impl hL0Impl, Nat.mul_pos he0 hL0Impl, hL0Impl, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hsum L frameInProof_16).trans ((powBoundInProof_6 hG (by norm_num : 14 ≤ 99)).trans (liftInProof_39.2 s))
  · calc s * (M * L) = s * M * L := by ring
      _ ≤ (s + 1) * e * L := Nat.mul_le_mul_right _ hMatrixDistinct
      _ = (s + 1) * (e * L) := by ring
  · exact fun h => hValueEqZero_36 (ιB.injective (by rw [h, map_zero]))
  · refine algOfSize_8 ?_ ((hTB _ _).1 hCoeIInf_5)
    have : G s₁ = G^[11] s := by rw [hs₁, ← Function.iterate_succ_apply' G 10 s]
    rw [this]; exact (powBoundInProof_6 hG (by norm_num : 11 ≤ 99)).trans (liftInProof_39.2 s)
  · intro p a ha hp hasImpl
    refine ⟨fun r t ht hbel => ?_, fun z hz l hδ => ?_⟩
    · have hC := hAlgOfSize_9 p a r t hp ha hasImpl (famInProof_37 (bBound_2 hG s) ht) hbel
      have h := hCoeIInf_6.1 _ hC
      have : (Q.pow x p * a ^ e) ^ L * ιB F' = Q.pow x p ^ L * a ^ (e * L) * ιB F' := by ring
      rw [← this]; exact h
    · obtain ⟨Y, ι, x', z', κ, hκ, rangeInclusionDep, hgood, hgen, algebraMapInProof_174, hLeadingCoeffEqHcoef, hC⟩ := hAlgOfSize_10 p a z l hp ha hasImpl hz hδ
      refine ⟨Y, ι, x', z', rangeInclusionDep ^ L * κ F', hgood, hgen, ?_, hCoeIInf_6.2 _ hC⟩
      rw [map_mul, map_pow, hLeadingCoeffEqHcoef, algebraMapInProof_174]; ring

end Arithmetic.MilnorWood.Cone
