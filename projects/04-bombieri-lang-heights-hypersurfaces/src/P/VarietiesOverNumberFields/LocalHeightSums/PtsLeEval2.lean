module
public import P.VarietiesOverNumberFields.LocalHeightSums.MvPolynomialMemIdealIdentity
public import P.VarietiesOverNumberFields.LocalHeightSums.ExistsIsMaxOrderIndexSet
public import P.VarietiesOverNumberFields.LocalHeightSums.NormLeBound
public import P.VarietiesOverNumberFields.LocalHeightSums.ExistsClosedsMvPolynomial
public import P.VarietiesOverNumberFields.LocalHeightSums.ExistsDim
public import P.VarietiesOverNumberFields.LocalHeightSums.PlaceBound
public import P.VarietiesOverNumberFields.LocalHeightSums.SumLeSubmoduleSubfield

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.IdealSheafHeights.ArithmeticConditionCondition_14
open NumberField Module TopologicalSpace Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Arithmetic.CompleteVarieties Variety
open Arithmetic.CompleteVarieties.ArithmeticCondition_9 (existsClosedsMvPolynomial placeBound sumLeSubmoduleSubfield exists_isMaxOrderIndexSet existsDim_2)

theorem hDEqn {k : Type} [Field k] {V : Variety k} {D : V.Divisor} {U : V.X.affineOpens}
    {f : V.K} (hf : D.EqnCondition_3 U f) {x : V.X} (hx : x ∈ U.1) (hs : x ∉ D.supportIdentity_2) : IsUnitAt x f := by
  have hu : IsUnitAt x (D.eqn x) := by
    by_contra h
    exact hs h
  have h := (hf x hx).mul hu
  rwa [div_mul_cancel₀ _ (D.eqnNeZero x)] at h

theorem placeGtLog (hL : NumberFieldPlaceCondition) {k : Type} [Field k] {V : Variety k} {F : Type} [Field F]
    [NumberField F] [Algebra k F] (P : V.Point F) {q : ℕ} (f : Fin (q + 1) → V.K) (hf : ∀ i, IsUnitAt P.pt (f i))
    (c : Place F → Fin (q + 1)) : (fun w : Place F ↦ -Real.log (w.norm (P.value (f (c w))))).support.Finite := by
  refine (Set.finite_iUnion fun i ↦ ((hL F).2.2.1 _ ((P.valueIff).2 (hf i))).1).subset ?_
  intro w hw
  refine Set.mem_iUnion.2 ⟨c w, fun h₁ ↦ hw ?_⟩
  simp [h₁]

theorem ptsLeEval (hL : NumberFieldPlaceCondition) (isIntegralInProof_181 : NumberFieldEqnConditionCondition) (containsSpecialLinearLog : NumberFieldCondition_9) (finrankInProof_22 : NumberFieldDimCondition)
    (hRankEqDim : RankDimCondition) (formHeightImpl : NumberFieldCharZeroCondition) (finrankInProof_27 : NumberFieldAdjoinCondition) (finrankInProof_25 : CompleteVarieties.NumberFieldAffineOpensCondition)
    (finrankInProof_26 : ClosedsSupportIdentityCondition) (leMaxRight : IdealSheafDataSupportCondition) (nInProof_5 : IdealSheafHeights.NumberFieldAffineOpensCondition) {G₀ : ℕ → ℕ}
    (finrankInProof_28 : NumberFieldPointCondition G₀) {e : ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℝ → ℝ} (hAB : IdealSheafHeights.NumberFieldDimCondition_4 e err)
    (k : Type) [Field k] [NumberField k] (V : Variety k) (K A : V.Divisor) (p : ℕ)
    (Y W : Fin p → V.X.IdealSheafData) (c : Fin p → ℚ≥0) (hK : K.IsHomogeneousEvalCondition) (hA : A.AtTopDimCondition)
    (hYW : ∀ i, ValuationSubringIsDivisorial_2 (Y i) (c i) (W i)) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : ℕ, ∀ E : Finset ℕ, ∃ Z : Closeds V.X, Z ≠ ⊤ ∧
      ∀ (hXIdentity_3 submoduleSubfield_3 : V.LocalHeight) (naturalInProof_2 liftInProof : Fin p → V.LocalHeight), K.IsWeilFunction hXIdentity_3 → A.IsWeilFunction submoduleSubfield_3 →
        (∀ i, AffineOpensEqnConditionCondition (Y i) (naturalInProof_2 i)) → (∀ i, AffineOpensEqnConditionCondition (W i) (liftInProof i)) → ∃ C : ℝ,
          ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F), P.pt ∉ Z →
            e g (finrank ℚ F) ∈ E → ∀ (T : Finset (Place F)) (j : T → Fin p),
              hXIdentity_3.height P + (∑ w : T, ((c (j w) : ℝ) * naturalInProof_2 (j w) F P w - liftInProof (j w) F P w - w.1.logNorm)) /
                  finrank k F ≤
                err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank k F + ε * submoduleSubfield_3.height P + C := by
  classical
  obtain ⟨m, σ, hσ⟩ := containsSpecialLinearLog k V A hA
  let elimInProof_173 : Bool → V.Divisor := fun b ↦ cond b A K
  obtain ⟨q, s, 𝒜, hNeInProof, heq⟩ := isIntegralInProof_181 k V Bool elimInProof_173
  choose f hf using heq
  obtain ⟨φ, hφ⟩ := existsDim_2 hRankEqDim finrankInProof_22 formHeightImpl K hK 𝒜.τ 𝒜.independent
  choose sz heightLeFinrank using (finrankInProof_22 k V 𝒜.τ 𝒜.independent).1
  let I : Fin p ⊕ Fin p → V.X.IdealSheafData := Sum.elim Y W
  choose memOfValuationLeOne_2 hI hI0 nInProof_8 using fun o ↦ mvPolynomialMemIdealIdentity leMaxRight 𝒜 (I o)
  obtain ⟨n₀, hn₀⟩ := existsRangeBoundRange memOfValuationLeOne_2
  obtain ⟨g₁, hg₁⟩ := existsRangeBoundRange fun x : Fin (q + 1) × Fin s ↦ sz (𝒜.t x.1 x.2)
  obtain ⟨g₂, hg₂⟩ := existsRangeBoundRange fun x : Bool × Fin (q + 1) ↦ sz (f x.1 x.2)
  obtain ⟨g₃, hg₃⟩ := existsRangeBoundRange fun l : Fin (V.dim + 1) ↦ sz (σ l)
  obtain ⟨g₄, hg₄⟩ := existsRangeBoundRange fun x : (Fin p ⊕ Fin p) × Fin (q + 1) × Fin n₀ ↦ sz (hI x.1 x.2.1 x.2.2)
  obtain ⟨zMod_276, hPowIdentity_186⟩ := existsRangeBoundRange fun i : Fin p ↦ (c i).num + (c i).den
  obtain ⟨M₀, hOneBound_23⟩ := existsRangeBoundRange fun i : Fin p ↦ ⌈((c i : ℚ≥0) : ℝ)⌉₊
  set g : ℕ := g₁ + g₂ + g₃ + g₄ + zMod_276 + q + s + m + sz φ + ⌈1 / ε⌉₊ + n₀ + 1 with hg
  have modelCondition_11 : 𝒜.CardNatAbsCondition g := ⟨by omega, fun i j ↦ algOfSize (by have : sz (𝒜.t i j) ≤ g₁ := hg₁ (i, j); omega) (heightLeFinrank _)⟩
  have hasCompactSupportInProof_6 : AlgOfSize g 𝒜.τ φ := algOfSize (by omega) (heightLeFinrank φ)
  have hfsImpl : ∀ b i, AlgOfSize g 𝒜.τ (f b i) := fun b i ↦ algOfSize (by have : sz (f b i) ≤ g₂ := hg₂ (b, i); omega) (heightLeFinrank _)
  have sizedInProof_31 : ∀ l, AlgOfSize g 𝒜.τ (σ l) := fun l ↦ algOfSize (by have := hg₃ l; omega) (heightLeFinrank _)
  have hmgImpl : m ≤ g := by omega
  have hSingleEqBy : 1 / ((g : ℝ) + 1) ≤ ε := by
    have h₁ := Nat.le_ceil (1 / ε)
    have h₂ : (⌈1 / ε⌉₊ : ℝ) ≤ g := by exact_mod_cast (by omega : ⌈1 / ε⌉₊ ≤ g)
    exact (one_div_le (by positivity) hε).2 (by linarith)
  let H : (Fin p ⊕ Fin p) → Fin (q + 1) → Fin g → V.K := fun o a l ↦ hI o a l
  have hKeyIdentity_9 : ∀ o a, RegAtCondition_2 (I o) (𝒜.U a) (H o a) := fun o a ↦
    nInProof_8 o a g (by have := hn₀ o; omega)
  have hHs : ∀ o a l, AlgOfSize g 𝒜.τ (H o a l) := by
    intro o a l
    by_cases hl : (l : ℕ) < n₀
    · exact algOfSize (by have : sz (H o a l) ≤ g₄ := hg₄ (o, a, ⟨l, hl⟩); omega) (heightLeFinrank _)
    · have h0 : H o a l = 0 := hI0 o a l (by have := hn₀ o; omega)
      rw [h0]
      exact algOfSize_2 _ (by omega)
  have hcg : ∀ i, (c i).num + (c i).den ≤ g := fun i ↦ by have := hPowIdentity_186 i; omega
  have hcM : ∀ i, ((c i : ℚ≥0) : ℝ) ≤ M₀ := fun i ↦
    (Nat.le_ceil _).trans (by exact_mod_cast hOneBound_23 i)
  refine ⟨g, fun E ↦ ?_⟩
  obtain ⟨Z₁, dependsOnInProof_15, hInsert_2⟩ := existsClosedsMvPolynomial finrankInProof_26 𝒜 hNeInProof (insert (G₀ g) E) {σ 0}
    (by simpa [eq_comm] using hσ.2.1) elimInProof_173
  have hIneImpl : ∀ o, (I o).support ≠ ⊤ := by
    rintro (i | i)
    · exact (leMaxRight k V (Y i)).1 (hYW i).1
    · exact (leMaxRight k V (W i)).1 (hYW i).2.1
  let closedsElim : Option (Fin p ⊕ Fin p) → Closeds V.X := fun o ↦ o.elim Z₁ fun o' ↦ (I o').support
  obtain ⟨Z, hZImpl, hZLePow⟩ := (finrankInProof_26 k V).2.2 _ closedsElim (by rintro (_ | o); exacts [dependsOnInProof_15, hIneImpl o])
  refine ⟨Z, hZImpl, fun hXIdentity_3 submoduleSubfield_3 naturalInProof_2 liftInProof hValueNonneg_38 hlAImpl hLLeY hMvPolynomialPrimeCompl ↦ ?_⟩
  let N : ℕ+ := factorial (G₀ g)
  obtain ⟨SubfieldAlgebraicIndependent_2, extInProof_15⟩ := ArithmeticCondition_9.normLeBound_2 hL finrankInProof_25 𝒜 K hXIdentity_3 (f false) hValueNonneg_38 (hf false) N
  obtain ⟨MulIdentityElimBoundCondition, hNoetherian⟩ := ArithmeticCondition_9.normLeBound_2 hL finrankInProof_25 𝒜 A submoduleSubfield_3 (f true) hlAImpl (hf true) N
  let memOfValuationLeOne_3 : Fin p ⊕ Fin p → V.LocalHeight := Sum.elim naturalInProof_2 liftInProof
  have hLMemI : ∀ o, AffineOpensEqnConditionCondition (I o) (memOfValuationLeOne_3 o) := by
    rintro (i | i)
    exacts [hLLeY i, hMvPolynomialPrimeCompl i]
  choose FderivCondition hIdealEqPosOfNeZero_2 using fun o ↦ normLeBound_2 hL nInProof_5 𝒜 (I o) (memOfValuationLeOne_3 o) (H o) (hLMemI o) (hKeyIdentity_9 o) N
  obtain ⟨N'', hNLeM⟩ := placeBound hL finrankInProof_27 𝒜 A (f true) (hf true) m (σ 0) (hσ.2.2.1 0) N
  let GaussianRealDistCondition : ℕ+ := SubfieldAlgebraicIndependent_2 * MulIdentityElimBoundCondition * ∏ o, FderivCondition o
  let NT : ℕ+ := GaussianRealDistCondition ^ (M₀ + 1)
  have hFinrankLeFactorial : SubfieldAlgebraicIndependent_2 ∣ GaussianRealDistCondition := dvd_mul_of_dvd_left (dvd_mul_right SubfieldAlgebraicIndependent_2 MulIdentityElimBoundCondition) _
  have hdA : MulIdentityElimBoundCondition ∣ GaussianRealDistCondition := dvd_mul_of_dvd_left (dvd_mul_left MulIdentityElimBoundCondition SubfieldAlgebraicIndependent_2) _
  have isIntegralInProof_188 : ∀ o, FderivCondition o ∣ GaussianRealDistCondition := fun o ↦ dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ o)) _
  have hdT : GaussianRealDistCondition ∣ NT := dvd_pow_self GaussianRealDistCondition (Nat.succ_ne_zero M₀)
  refine ⟨2 * finrank ℚ k * ((2 + ε) * Real.log (NT : ℕ) + ε * Real.log (N'' : ℕ)),
    fun F _ _ _ P hAddLeZ hE T j ↦ ?_⟩
  have hoff : ∀ o, P.pt ∉ (closedsElim o : Set V.X) := fun o h ↦ hAddLeZ (hZLePow o h)
  obtain ⟨hallImpl, hunit, hsupp, hExceptionalIdentity⟩ := hInsert_2 F P (hoff none)
  have hSupportIdentity_21 : ∀ o, P.pt ∉ (I o).support := fun o ↦ hoff (some o)
  have hResolveLeftIdentity_2 := (finrankInProof_28 g k V q s 𝒜 modelCondition_11 F P hallImpl).resolve_left
    (hExceptionalIdentity _ (Finset.mem_insert_self _ _))
  choose b hb using fun w ↦ exists_isMaxOrderIndexSet 𝒜 P ⟨0, hallImpl 0⟩ w
  have hcoord : ∀ (w : Place F) l, w.norm (P.value (𝒜.t (b w) l)) ≤ w.bound N := fun w ↦ hResolveLeftIdentity_2 w (b w) (hb w)
  have hineq := ((hAB g k V q s 𝒜 K A φ (f false) (f true) m σ modelCondition_11 hφ hasCompactSupportInProof_6
    (fun i ↦ ⟨hf false i, hfsImpl false i⟩) hσ hmgImpl sizedInProof_31 (fun i ↦ ⟨hf true i, hfsImpl true i⟩) F P hallImpl).resolve_left
    (hExceptionalIdentity _ (Finset.mem_insert_of_mem hE))) b T (fun w ↦ Y (j w)) (fun w ↦ W (j w)) (fun w ↦ c (j w))
    (fun w ↦ H (.inl (j w)) (b w)) (fun w ↦ H (.inr (j w)) (b w)) hb
    (fun w ↦ ⟨hYW (j w), hcg (j w), hKeyIdentity_9 (.inl (j w)) (b w), hKeyIdentity_9 (.inr (j w)) (b w),
      fun i ↦ ⟨hHs _ _ i, hHs _ _ i⟩⟩)
  obtain ⟨locInProof_64, hLogBound_42⟩ : ∃ u : Place F → ℝ, ∀ w (h : w ∈ T),
      u w = (c (j ⟨w, h⟩) : ℝ) * naturalInProof_2 (j ⟨w, h⟩) F P w - liftInProof (j ⟨w, h⟩) F P w :=
    ⟨fun w ↦ if h : w ∈ T then (c (j ⟨w, h⟩) : ℝ) * naturalInProof_2 (j ⟨w, h⟩) F P w - liftInProof (j ⟨w, h⟩) F P w else 0,
      fun w h ↦ by simp [h]⟩
  obtain ⟨submoduleInProof_51, hAlgebraMapEqAeval_2⟩ : ∃ u : Place F → ℝ, ∀ w (h : w ∈ T),
      u w = -(c (j ⟨w, h⟩) : ℝ) * Real.log (⨆ i, w.norm (P.value (H (.inl (j ⟨w, h⟩)) (b w) i))) +
        Real.log (⨆ i, w.norm (P.value (H (.inr (j ⟨w, h⟩)) (b w) i))) :=
    ⟨fun w ↦ if h : w ∈ T then
        -(c (j ⟨w, h⟩) : ℝ) * Real.log (⨆ i, w.norm (P.value (H (.inl (j ⟨w, h⟩)) (b w) i))) +
          Real.log (⨆ i, w.norm (P.value (H (.inr (j ⟨w, h⟩)) (b w) i))) else 0,
      fun w h ↦ by simp [h]⟩
  have hSLeMul_2 : ∑ w : T, ((c (j w) : ℝ) * naturalInProof_2 (j w) F P w - liftInProof (j w) F P w - w.1.logNorm) =
      ∑ w ∈ T, (locInProof_64 w - w.logNorm) := by
    rw [← Finset.sum_coe_sort T]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [hLogBound_42 w w.2]
  have hLogIdentity_54 : ∑ w : T, (-(c (j w) : ℝ) * Real.log (⨆ i, w.1.norm (P.value (H (.inl (j w)) (b w) i))) +
        Real.log (⨆ i, w.1.norm (P.value (H (.inr (j w)) (b w) i))) - w.1.logNorm) =
      ∑ w ∈ T, (submoduleInProof_51 w - w.logNorm) := by
    rw [← Finset.sum_coe_sort T]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [hAlgebraMapEqAeval_2 w w.2]
  have hLogEqLogNonneg_126 : ∀ w : Place F, 0 ≤ Real.log (w.bound GaussianRealDistCondition) := fun w ↦ Real.log_nonneg ((hL F).2.1 w GaussianRealDistCondition 1).1
  have cardInProof_125 : ∀ w : Place F, ((M₀ : ℝ) + 1) * Real.log (w.bound GaussianRealDistCondition) = Real.log (w.bound NT) := fun w ↦ by
    rw [logIdentity_53 hL w GaussianRealDistCondition (M₀ + 1)]
    push_cast
    ring
  have aevalPderiv_5 : ∀ w : Place F, |hXIdentity_3 F P w - -Real.log (w.norm (P.value (f false (b w))))| ≤ Real.log (w.bound NT) :=
    fun w ↦ by
      rw [sub_neg_eq_add]
      exact ((extInProof_15 F P w (b w) (hb w).1 (hsupp false) (hcoord w)).trans (logBound_366 hL w hFinrankLeFactorial)).trans
        (logBound_366 hL w hdT)
  have hAb : ∀ w : Place F, |submoduleSubfield_3 F P w - -Real.log (w.norm (P.value (f true (b w))))| ≤ Real.log (w.bound NT) :=
    fun w ↦ by
      rw [sub_neg_eq_add]
      exact ((hNoetherian F P w (b w) (hb w).1 (hsupp true) (hcoord w)).trans (logBound_366 hL w hdA)).trans
        (logBound_366 hL w hdT)
  have hDb : ∀ w ∈ T, locInProof_64 w ≤ submoduleInProof_51 w + Real.log (w.bound NT) := fun w hw ↦ by
    rw [hLogBound_42 w hw, hAlgebraMapEqAeval_2 w hw, ← cardInProof_125 w]
    set i := j ⟨w, hw⟩
    have hY : |naturalInProof_2 i F P w + Real.log (⨆ l, w.norm (P.value (H (.inl i) (b w) l)))| ≤ Real.log (w.bound (FderivCondition (.inl i))) :=
      hIdealEqPosOfNeZero_2 (.inl i) F P w (b w) (hb w).1 (hSupportIdentity_21 (.inl i)) (hcoord w)
    have hW : |liftInProof i F P w + Real.log (⨆ l, w.norm (P.value (H (.inr i) (b w) l)))| ≤ Real.log (w.bound (FderivCondition (.inr i))) :=
      hIdealEqPosOfNeZero_2 (.inr i) F P w (b w) (hb w).1 (hSupportIdentity_21 (.inr i)) (hcoord w)
    have hY' := (le_abs_self _).trans (hY.trans (logBound_366 hL w (isIntegralInProof_188 (.inl i))))
    have hW' := (neg_le_abs _).trans (hW.trans (logBound_366 hL w (isIntegralInProof_188 (.inr i))))
    have hc0 : (0 : ℝ) ≤ c i := by positivity
    have hcY := mul_le_mul_of_nonneg_left hY' hc0
    have hcM' : (c i : ℝ) * Real.log (w.bound GaussianRealDistCondition) ≤ M₀ * Real.log (w.bound GaussianRealDistCondition) :=
      mul_le_mul_of_nonneg_right (hcM i) (hLogEqLogNonneg_126 w)
    nlinarith
  have hfK := placeGtLog hL P (f false)
    (fun i ↦ hDEqn (hf false i) (hallImpl i) (hsupp false)) b
  have hlowImpl := hNLeM F P b (fun w ↦ (hb w).1) (hsupp true) (hunit _ (Finset.mem_singleton_self _)) hcoord
  have hest := sumLeSubmoduleSubfield hL NT N'' (fun w ↦ hXIdentity_3 F P w) (fun w ↦ submoduleSubfield_3 F P w)
    (fun w ↦ -Real.log (w.norm (P.value (f false (b w)))))
    (fun w ↦ -Real.log (w.norm (P.value (f true (b w))))) locInProof_64 submoduleInProof_51 T m g ε
    (err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)) hσ.1 hSingleEqBy hfK hlowImpl.1 aevalPderiv_5 hAb hDb
    (by rw [← hLogIdentity_54]; exact hineq) hlowImpl.2
  have : FiniteDimensional k F := Module.Finite.of_restrictScalars_finite ℚ k F
  have hd : (0 : ℝ) < finrank k F := by exact_mod_cast Module.finrank_pos
  have hdegImpl : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ k F).symm
  rw [hSLeMul_2]
  unfold LocalHeight.height
  rw [← add_div, div_le_iff₀ hd, add_mul, add_mul, div_mul_cancel₀ _ hd.ne', mul_assoc ε,
    div_mul_cancel₀ _ hd.ne']
  rw [hdegImpl] at hest
  linarith [hest]

end Arithmetic.CompleteVarieties.IdealSheafHeights.ArithmeticConditionCondition_14
