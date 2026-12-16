module
public import P.FaltingsHeightBounds.SmoothPlaceValuations.ValuationCondition
public import P.FaltingsHeightBounds.SmoothPlaceValuations.HlDFunLike

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces
open Dual IntermediateField Filter
open scoped NNReal

namespace CoeffFrameCondition

variable {F : Type} [Field F] [Algebra AlgebraicClosureCarrier F]

theorem powIdentity_921 (G : PointsImpl F) {ν : F →ₐ[AlgebraicClosureCarrier] F} {q : ℕ} (hν : G.pt ν = q • G.pt (AlgHom.id AlgebraicClosureCarrier F))
    {Ω : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (x : F →ₐ[AlgebraicClosureCarrier] Ω) (n : ℕ) :
    G.pt (x.comp (ν ^ n)) = q ^ n • G.pt x := by
  induction n generalizing x with
  | zero => rw [pow_zero, pow_zero, one_smul]; rfl
  | succ n ih =>
    have h : x.comp (ν ^ (n + 1)) = (x.comp ν).comp (ν ^ n) := by
      rw [pow_succ', AlgHom.comp_assoc]; rfl
    rw [h, ih, ← G.map_pt, hν, map_nsmul, G.map_pt, AlgHom.comp_id, smul_smul, ← pow_succ]

theorem powEqAdd_35 (G : PointsImpl F) {Ψ : Type} [Field Ψ] [Algebra AlgebraicClosureCarrier Ψ] (τ : Ψ ≃ₐ[AlgebraicClosureCarrier] Ψ) (c : F →ₐ[AlgebraicClosureCarrier] Ψ)
    (D : G.P Ψ) (hc : G.pt ((τ : Ψ →ₐ[AlgebraicClosureCarrier] Ψ).comp c) = G.pt c + D) (hD : G.map (τ : Ψ →ₐ[AlgebraicClosureCarrier] Ψ) D = D) (k : ℕ) :
    G.pt (((τ ^ k : Ψ ≃ₐ[AlgebraicClosureCarrier] Ψ) : Ψ →ₐ[AlgebraicClosureCarrier] Ψ).comp c) = G.pt c + k • D := by
  induction k with
  | zero =>
    have h : ((τ ^ 0 : Ψ ≃ₐ[AlgebraicClosureCarrier] Ψ) : Ψ →ₐ[AlgebraicClosureCarrier] Ψ).comp c = c := by ext y; simp
    rw [h, zero_smul, add_zero]
  | succ k ih =>
    have h : ((τ ^ (k + 1) : Ψ ≃ₐ[AlgebraicClosureCarrier] Ψ) : Ψ →ₐ[AlgebraicClosureCarrier] Ψ).comp c =
        (τ : Ψ →ₐ[AlgebraicClosureCarrier] Ψ).comp (((τ ^ k : Ψ ≃ₐ[AlgebraicClosureCarrier] Ψ) : Ψ →ₐ[AlgebraicClosureCarrier] Ψ).comp c) := by
      ext y; simp [pow_succ', AlgEquiv.mul_apply]
    rw [h, ← G.map_pt, ih, map_add, G.map_pt, hc, map_nsmul, hD, succ_nsmul]
    abel

theorem powIdentity_155 {Ψ : Type} [Field Ψ] [Algebra AlgebraicClosureCarrier Ψ] (W : Valuation Ψ ℝ≥0) (τ : Ψ ≃ₐ[AlgebraicClosureCarrier] Ψ) {ρ : ℝ≥0}
    (hρ : ρ < 1) (h : ∀ f, W (τ f - f) ≤ ρ * W f) (k : ℕ) (y : Ψ) : W ((τ ^ k) y) = W y := by
  have one : ∀ y, W (τ y) = W y := fun y => by
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · have hlt : W (τ y - y) < W y := (h y).trans_lt (mul_lt_of_lt_one_left (W.pos_iff.2 hy) hρ)
      calc W (τ y) = W ((τ y - y) + y) := by rw [sub_add_cancel]
        _ = W y := W.map_add_eq_of_lt_right hlt
  induction k generalizing y with
  | zero => rfl
  | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, one, ih]

theorem haBasis (hR : ValuationCondition_27) (hL : ValuationAdjoinCondition_2) : FilterConditionFreeRingCondition := by
  intro K hP hSubmoduleLeM hFUImpl hT hC F _ _ G s g Ω _ _ w₀ a a' ν m η hm hν hfix hch ha ha' finsuppSingle_53 f hf
  obtain ⟨T, isPreconnectedInProof_12⟩ := hch
  have basis := isPreconnectedInProof_12.frame.basis
  obtain ⟨Ψ, _, _, W, c, e, τ, ρ, hW, hWe, transcendentalAlgebraMap_9, hcc, hLe_54, hCardLeG, hρ, hOfComplex⟩ := finsuppSingle_53
  have hPowIdentity_923 : ∀ n z, η ((ν ^ n) z) = η z := by
    intro n; induction n with
    | zero => intro z; rfl
    | succ n ih => intro z; rw [pow_succ, AlgHom.mul_apply, ih]; exact DFunLike.congr_fun hfix z
  have hDFunLikeIdentity : ∀ z, W (e z) = w₀ z := fun z => DFunLike.congr_fun hWe z
  have hFilterIdentity_20 : ∀ y : F →ₐ[AlgebraicClosureCarrier] Ω, filterInProof_3 w₀ y = η → ∀ n, filterInProof_3 w₀ (y.comp (ν ^ n)) = η := fun y hy n =>
    Valuation.ext fun z => (DFunLike.congr_fun hy ((ν ^ n) z)).trans (hPowIdentity_923 n z)
  have hFixingSubgroupEqMemFixingSubgroup : ∀ (k : ℕ) z, (τ ^ k) (e z) = e z := by
    intro k; induction k with
    | zero => intro z; rfl
    | succ k ih => intro z; rw [pow_succ', AlgEquiv.mul_apply, ih, hLe_54]
  have hPowIdentity_670 : ∀ (k : ℕ) (y : F →ₐ[AlgebraicClosureCarrier] Ω), ((τ ^ k : Ψ ≃ₐ[AlgebraicClosureCarrier] Ψ) : Ψ →ₐ[AlgebraicClosureCarrier] Ψ).comp (e.comp y) = e.comp y :=
    fun k y => AlgHom.ext fun z => hFixingSubgroupEqMemFixingSubgroup k (y z)
  have hAddIdentity_385 : G.pt ((τ : Ψ →ₐ[AlgebraicClosureCarrier] Ψ).comp c) = G.pt c + (G.pt (e.comp a') - G.pt (e.comp a)) := by
    rw [hCardLeG, map_sub, G.map_pt, G.map_pt]
  have hD : G.map (τ : Ψ →ₐ[AlgebraicClosureCarrier] Ψ) (G.pt (e.comp a') - G.pt (e.comp a)) = G.pt (e.comp a') - G.pt (e.comp a) := by
    rw [map_sub, G.map_pt, G.map_pt]
    rw [show (τ : Ψ →ₐ[AlgebraicClosureCarrier] Ψ).comp (e.comp a') = e.comp a' from hPowIdentity_670 1 a',
      show (τ : Ψ →ₐ[AlgebraicClosureCarrier] Ψ).comp (e.comp a) = e.comp a from hPowIdentity_670 1 a]
  obtain ⟨Φ, _, _, γ, α, hMemInsertSelfIdentity⟩ := (hP F F).1 g T basis
  obtain ⟨ι, hι⟩ := G.neg
  have hMapPt_5 : ∀ {Ω' : Type} [Field Ω'] [Algebra AlgebraicClosureCarrier Ω'] (x : F →ₐ[AlgebraicClosureCarrier] Ω'), G.pt (x.comp ι) = -G.pt x := by
    intro Ω' _ _ x; rw [← G.map_pt, hι, map_neg, G.map_pt, AlgHom.comp_id]
  have hMapPt_3 : ∀ y, ι (ι y) = y := fun y =>
    DFunLike.congr_fun (G.injective (ι.comp ι) (AlgHom.id AlgebraicClosureCarrier F) (by rw [hMapPt_5, hι, neg_neg])) y
  have hMapPt_4 := ((hP F F).2 Φ γ α).2.1.1 hMemInsertSelfIdentity
  have hMapPt_6 := ((hP F F).2 Φ γ α).1 hMapPt_4.1
  have hByIdentity_717 : LetIToAlgebraCondition (α.comp ι) γ := by
    intro n x hx
    exact hMapPt_6 n (ι ∘ x) (hx.map' ι.toLinearMap (LinearMap.ker_eq_bot.2 (ι : F →+* F).injective))
  have mulMemLinearMap : Set.range (α.comp ι) = Set.range α := by
    ext y; constructor
    · rintro ⟨z, rfl⟩; exact ⟨ι z, rfl⟩
    · rintro ⟨z, rfl⟩; exact ⟨ι z, by simp [hMapPt_3]⟩
  have hMapPt_2 : IsCompositumAlgebraMapCondition_2 (α.comp ι) γ :=
    ((hP F F).2 Φ (α.comp ι) γ).2.1.2 ⟨hByIdentity_717, by rw [mulMemLinearMap, Set.union_comm]; exact hMapPt_4.2⟩
  obtain ⟨τ₀, -, hAlgHomBasis, isSymmInProof_32⟩ := hT F G s g T F Φ (α.comp ι) γ (AlgHom.id AlgebraicClosureCarrier F) basis hMapPt_2
  have hSubIdentity_63 : G.pt ((τ₀ : Φ →ₐ[AlgebraicClosureCarrier] Φ).comp (α.comp ι)) = G.pt γ - G.pt α := by
    rw [isSymmInProof_32, hMapPt_5, AlgHom.comp_id]; abel
  have gen : adjoin AlgebraicClosureCarrier (Set.range ((τ₀ : Φ →ₐ[AlgebraicClosureCarrier] Φ).comp (α.comp ι)) ∪ Set.range γ) = ⊤ :=
    (((hP F F).2 Φ _ γ).2.1.1 hAlgHomBasis).2
  have lift : ∀ y : F →ₐ[AlgebraicClosureCarrier] Ω, ∃ l : Φ →ₐ[AlgebraicClosureCarrier] Ψ, l.comp γ = c ∧ l.comp α = e.comp y := fun y =>
    ((hP F F).2 Ψ c (e.comp y)).2.2 Φ γ α hMemInsertSelfIdentity
      ((hSubmoduleLeM F F Ψ c (e.comp y) s W hW fun n x h e' => transcendentalAlgebraMap_9 n x h (y ∘ e')).2.2 g hcc)
  choose L liftInProof_69 hPosIdentity_3 using lift
  have key : ∀ y : F →ₐ[AlgebraicClosureCarrier] Ω, filterInProof_3 w₀ y = η → AlgebraMapCondition_9 s (filterInProof_3 W (L y)) ∧ LeadInlCarrier s (filterInProof_3 W (L y)) γ α ∧
      filterInProof_3 (filterInProof_3 W (L y)) γ = filterInProof_3 W c ∧ filterInProof_3 (filterInProof_3 W (L y)) α = η := by
    intro y hy
    have hCardIdentity_21 : ∀ z, L y (γ z) = c z := fun z => DFunLike.congr_fun (liftInProof_69 y) z
    have hSubmoduleIdentity_18 : ∀ z, L y (α z) = e (y z) := fun z => DFunLike.congr_fun (hPosIdentity_3 y) z
    refine ⟨⟨fun c' => (congrArg W ((L y).commutes c')).trans (hW.1 c'), fun x => hW.2 (L y x)⟩, ?_,
      Valuation.ext fun z => congrArg W (hCardIdentity_21 z),
      Valuation.ext fun z => (congrArg W (hSubmoduleIdentity_18 z)).trans ((hDFunLikeIdentity _).trans (DFunLike.congr_fun hy z))⟩
    intro n x hx e'
    have h1 := transcendentalAlgebraMap_9 n x (fun cc => (congrArg W (hCardIdentity_21 _)).symm.trans (hx cc)) (y ∘ e')
    show W (L y (∑ i, γ (x i) * α (e' i))) = Finset.univ.sup fun i => W (L y (α (e' i)))
    simp only [map_sum, map_mul, hCardIdentity_21, hSubmoduleIdentity_18]
    exact h1
  have ltOfLtOfEq : ∀ y : F →ₐ[AlgebraicClosureCarrier] Ω, filterInProof_3 w₀ y = η → filterInProof_3 W (L y) = filterInProof_3 W (L a) := by
    intro y hy
    have isNonarchimedeanFactorial := key a ha
    have grpOverEqSpan := key y hy
    exact hFUImpl F F Φ γ α s (filterInProof_3 W (L a)) isNonarchimedeanFactorial.1 g (filterInProof_3 W (L y)) grpOverEqSpan.1 hMemInsertSelfIdentity (by rw [isNonarchimedeanFactorial.2.2.1]; exact hcc) isNonarchimedeanFactorial.2.1
      grpOverEqSpan.2.1 (by rw [grpOverEqSpan.2.2.1, isNonarchimedeanFactorial.2.2.1]) (by rw [grpOverEqSpan.2.2.2, isNonarchimedeanFactorial.2.2.2])
  have hCardIdentity_21 : ∀ (y : F →ₐ[AlgebraicClosureCarrier] Ω) z, L y (γ z) = c z := fun y z => DFunLike.congr_fun (liftInProof_69 y) z
  have hSubmoduleIdentity_18 : ∀ (y : F →ₐ[AlgebraicClosureCarrier] Ω) z, L y (α z) = e (y z) := fun y z => DFunLike.congr_fun (hPosIdentity_3 y) z
  have lval : ∀ n, filterInProof_3 W (L (a.comp (ν ^ n))) = filterInProof_3 W (L a) := fun n => ltOfLtOfEq _ (hFilterIdentity_20 a ha n)
  have hFilterIdentity_17 : ∀ n, filterInProof_3 W (((τ ^ (s.p ^ m) ^ n : Ψ ≃ₐ[AlgebraicClosureCarrier] Ψ) : Ψ →ₐ[AlgebraicClosureCarrier] Ψ).comp (L (a'.comp (ν ^ n)))) =
      filterInProof_3 W (L a) := fun n => (Valuation.ext fun z =>
        powIdentity_155 W τ hρ hOfComplex ((s.p ^ m) ^ n) (L (a'.comp (ν ^ n)) z)).trans (ltOfLtOfEq _ (hFilterIdentity_20 a' ha' n))
  have hMapPt : ∀ k : Φ →ₐ[AlgebraicClosureCarrier] Ψ, G.pt (k.comp ((τ₀ : Φ →ₐ[AlgebraicClosureCarrier] Φ).comp (α.comp ι))) =
      G.pt (k.comp γ) - G.pt (k.comp α) := fun k => by rw [← G.map_pt, hSubIdentity_63, map_sub, G.map_pt, G.map_pt]
  have agree : ∀ n z, (((τ ^ (s.p ^ m) ^ n : Ψ ≃ₐ[AlgebraicClosureCarrier] Ψ) : Ψ →ₐ[AlgebraicClosureCarrier] Ψ).comp (L (a'.comp (ν ^ n))))
      ((τ₀ : Φ →ₐ[AlgebraicClosureCarrier] Φ).comp (α.comp ι) z) = L (a.comp (ν ^ n)) ((τ₀ : Φ →ₐ[AlgebraicClosureCarrier] Φ).comp (α.comp ι) z) := by
    intro n z
    refine DFunLike.congr_fun (G.injective
      ((((τ ^ (s.p ^ m) ^ n : Ψ ≃ₐ[AlgebraicClosureCarrier] Ψ) : Ψ →ₐ[AlgebraicClosureCarrier] Ψ).comp (L (a'.comp (ν ^ n)))).comp
        ((τ₀ : Φ →ₐ[AlgebraicClosureCarrier] Φ).comp (α.comp ι)))
      ((L (a.comp (ν ^ n))).comp ((τ₀ : Φ →ₐ[AlgebraicClosureCarrier] Φ).comp (α.comp ι))) ?_) z
    rw [hMapPt, hMapPt, AlgHom.comp_assoc, liftInProof_69, AlgHom.comp_assoc, hPosIdentity_3, hPowIdentity_670, liftInProof_69, hPosIdentity_3, powEqAdd_35 G τ c _ hAddIdentity_385 hD,
      ← AlgHom.comp_assoc, ← AlgHom.comp_assoc, powIdentity_921 G hν, powIdentity_921 G hν, smul_sub]
    abel
  have conv := hL Φ Ψ W (filterInProof_3 W (L a)) (fun n => L (a.comp (ν ^ n)))
    (fun n => ((τ ^ (s.p ^ m) ^ n : Ψ ≃ₐ[AlgebraicClosureCarrier] Ψ) : Ψ →ₐ[AlgebraicClosureCarrier] Ψ).comp (L (a'.comp (ν ^ n))))
    _ lval hFilterIdentity_17 gen (by
      rintro y (⟨z, rfl⟩ | ⟨z, rfl⟩) ε hε
      · exact Eventually.of_forall fun n => by
          beta_reduce
          rw [agree n z, sub_self, map_zero]
          exact zero_le
      · have hcz : W (c z) + 1 ≠ 0 := by positivity
        obtain ⟨n₀, hn₀⟩ := hC Ψ s W τ ρ (ε / (W (c z) + 1)) hW hρ (div_pos hε (by positivity)) hOfComplex
        refine eventually_atTop.2 ⟨n₀, fun n hn => ?_⟩
        have e2 : (((τ ^ (s.p ^ m) ^ n : Ψ ≃ₐ[AlgebraicClosureCarrier] Ψ) : Ψ →ₐ[AlgebraicClosureCarrier] Ψ).comp (L (a'.comp (ν ^ n)))) (γ z) =
            (τ ^ s.p ^ (m * n)) (c z) := by
          rw [pow_mul]
          show (τ ^ (s.p ^ m) ^ n) (L (a'.comp (ν ^ n)) (γ z)) = _
          rw [hCardIdentity_21]
        beta_reduce
        rw [e2, hCardIdentity_21]
        calc _ ≤ ε / (W (c z) + 1) * W (c z) := hn₀ (m * n) (hn.trans (Nat.le_mul_of_pos_left n hm)) (c z)
          _ ≤ ε / (W (c z) + 1) * (W (c z) + 1) := by gcongr; exact le_add_of_nonneg_right zero_le_one
          _ = ε := div_mul_cancel₀ ε hcz)
  have close : ∀ᶠ n in atTop, ∀ i, w₀ (a ((ν ^ n) (T i)) - a' ((ν ^ n) (T i))) < 1 := by
    rw [eventually_all]; intro i
    filter_upwards [conv (α (T i)) (1 / 2) (by norm_num)] with n hn
    have e1 : L (a.comp (ν ^ n)) (α (T i)) = e (a ((ν ^ n) (T i))) := hSubmoduleIdentity_18 _ _
    have e2 : (((τ ^ (s.p ^ m) ^ n : Ψ ≃ₐ[AlgebraicClosureCarrier] Ψ) : Ψ →ₐ[AlgebraicClosureCarrier] Ψ).comp (L (a'.comp (ν ^ n)))) (α (T i)) =
        e (a' ((ν ^ n) (T i))) := by
      show (τ ^ (s.p ^ m) ^ n) (L (a'.comp (ν ^ n)) (α (T i))) = _
      rw [hSubmoduleIdentity_18]; exact hFixingSubgroupEqMemFixingSubgroup _ _
    beta_reduce at hn
    rw [e1, e2, ← map_sub, hDFunLikeIdentity] at hn
    rw [Valuation.map_sub_swap]
    exact hn.trans_lt (by norm_num)
  obtain ⟨n, hn⟩ := close.exists
  have algebraicIndependentIdentity : ContinuousOnPtsCondition s.v η (fun i => (ν ^ n) (T i)) := by
    intro P
    rw [← MvPolynomial.comp_aeval_apply, hPowIdentity_923]
    exact isPreconnectedInProof_12.algebraicIndependentIdentity P
  have indep : AlgebraicIndependent AlgebraicClosureCarrier (fun i => (ν ^ n) (T i)) := by
    rw [algebraicIndependent_iff]
    intro P hP0
    by_contra hNeInProof
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hNeInProof
    have h := algebraicIndependentIdentity P
    rw [hP0, map_zero] at h
    have hle : s.v (P.coeff d) ≤ 0 :=
      (Finset.le_sup (f := fun d => s.v (P.coeff d)) (MvPolynomial.mem_support_iff.2 hd)).trans h.symm.le
    exact hd ((Valuation.zero_iff _).1 (le_antisymm hle zero_le))
  exact hR F Ω s η w₀ a a' g _ (((K.dualInProof_6 AlgebraicClosureCarrier F g T).2.2 basis).2.1 _ indep) algebraicIndependentIdentity ha hn f hf

end CoeffFrameCondition

public theorem haBasisValuationCondition : FilterConditionFreeRingCondition := CoeffFrameCondition.haBasis CoeffFrameCondition.valuationCondition_36 CoeffFrameCondition.hlDFunLike

end Arithmetic.AbelianHeights.SmoothPlaces
