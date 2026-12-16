import P.SpecialClosureComplexity.AdicGaloisRepresentations.DetBound
import P.SpecialClosureComplexity.AdicGaloisRepresentations.MatrixCard

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.E
open Pointwise
theorem existsPrime_5 (n l : ℕ) [Fact l.Prime] : ∃ c ≤ l ^ (n * n), PureShimuraBounds.ValInvImpTheory.primeInProof_22 n l c := ⟨l ^ (n * n), le_rfl, fun G _ ϱ ξ G₂ s hN ⟨g₀, h₀, n₀⟩ => by
  obtain ⟨A, eA⟩ : ∃ A, A = Submodule.span ℤ_[l] (ϱ '' G₂) := ⟨_, rfl⟩
  have gAImpl : ∀ g ∈ G₂, ϱ g ∈ A := fun g h => eA ▸ Submodule.subset_span ⟨g, h, rfl⟩
  have ind : ∀ (W : Type) [AddCommGroup W] [Module ℤ_[l] W] (f : Matrix (Fin n) (Fin n) ℤ_[l] →ₗ[ℤ_[l]] W)
      (B : Submodule ℤ_[l] W), (∀ g ∈ G₂, f (ϱ g) ∈ B) → ∀ a ∈ A, f a ∈ B := fun W _ _ f B h a ha =>
    (Submodule.span_le (p := B.comap f)).2 (by rintro _ ⟨g, b, rfl⟩; exact h g b) (eA ▸ ha)
  have iterateAttributeLe : ∀ g ∈ G₂, ∀ a ∈ A, ϱ g * a ∈ A := fun g h => ind _ (LinearMap.mulLeft _ (ϱ g)) A fun g' h' => by
    simpa using gAImpl _ (G₂.mul_mem h h')
  have isAdicCompleteIdeal_2 : ∀ g, ∀ a ∈ A, ϱ g * a * ϱ g⁻¹ ∈ A := fun g =>
    ind _ (LinearMap.mulRight _ (ϱ g⁻¹) ∘ₗ LinearMap.mulLeft _ (ϱ g)) A fun g' h' => by simpa using gAImpl _ (hN.conj_mem _ h' g)
  have q : ∀ g ∈ G₂, ∀ g', ∀ a ∈ A, ϱ g' = ϱ g + (l : ℤ_[l]) • a → ∃ a ∈ A, ϱ (g⁻¹ * g') = 1 + (l : ℤ_[l]) • a :=
    fun g h g' a ha e => ⟨_, iterateAttributeLe _ (G₂.inv_mem h) a ha, by rw [map_mul, e, mul_add, ← map_mul, inv_mul_cancel, map_one,
      Matrix.mul_smul]⟩
  let N : Subgroup G :=
    { carrier := {g | g ∈ G₂ ∧ ∃ a ∈ A, ϱ g = 1 + (l : ℤ_[l]) • a}
      mul_mem' := fun {g g'} ⟨h, a, ha, e⟩ ⟨h', a', ha', e'⟩ => ⟨G₂.mul_mem h h', a + ϱ g * a', add_mem ha (iterateAttributeLe g h a' ha'), by
        rw [map_mul, e', mul_add, mul_one, Matrix.mul_smul, smul_add, ← add_assoc, ← e]⟩
      one_mem' := ⟨G₂.one_mem, 0, zero_mem _, by simp⟩
      inv_mem' := fun {g} ⟨h, a, ha, e⟩ => ⟨G₂.inv_mem h, by simpa using q g h 1 (-a) (neg_mem ha) (by simp [e])⟩ }
  obtain ⟨_, ⟨g₁, h₁, rfl⟩, aevalEqZero⟩ := wellFounded_dvdNotUnit.has_min ((fun g => ξ (ϱ (s * g))) '' G₂) ⟨_, g₀, h₀, rfl⟩
  have natDegreeBound : ∀ g ∈ G₂, ξ (ϱ (s * g₁)) ∣ ξ (ϱ (s * g)) := fun g h => by_contra fun c => aevalEqZero _ ⟨g, h, rfl⟩
    (dvdNotUnit_of_dvd_of_not_dvd ((ValuationRing.dvd_total _ _).resolve_left c) c)
  obtain ⟨k, hk⟩ := (Ideal.span {(l : ℤ_[l])}).exists_pow_inf_eq_pow_smul A
  have : Module.Finite ℤ_[l] A := Module.Finite.iff_fg.2 (IsNoetherian.noetherian A)
  let b := Module.finBasis ℤ_[l] A
  have inj : Function.Injective fun (x : G₂ ⧸ N.subgroupOf G₂) i => PadicInt.toZMod (b.repr ⟨_, gAImpl _ x.out.2⟩ i) :=
    fun x y e => by
      have : ∀ i, (l : ℤ_[l]) ∣ b.repr (⟨_, gAImpl _ y.out.2⟩ - ⟨_, gAImpl _ x.out.2⟩) i := fun i => by
        rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker,
          map_sub, Finsupp.sub_apply, map_sub, sub_eq_zero]
        exact (congrFun e i).symm
      choose t ht using this
      have e2 : (⟨_, gAImpl _ y.out.2⟩ - ⟨_, gAImpl _ x.out.2⟩ : A) = (l : ℤ_[l]) • b.equivFun.symm t :=
        b.equivFun.injective (funext fun i => by rw [map_smul, LinearEquiv.apply_symm_apply]; exact ht i)
      rw [← x.out_eq, ← y.out_eq]
      exact QuotientGroup.eq.2 ⟨(x.out⁻¹ * y.out).2, q _ x.out.2 _ _ (b.equivFun.symm t).2
        (eq_add_of_sub_eq' (congrArg Subtype.val e2))⟩
  have fin := Finite.of_injective _ inj
  refine ⟨g₁, h₁, N, k + 1, ⟨fun g ⟨h, a, ha, e⟩ g' => ⟨hN.conj_mem g h g', _, isAdicCompleteIdeal_2 g' a ha, ?_⟩⟩, fun _ h => h.1,
    Nat.card_pos.ne', (Nat.card_le_card_of_injective _ inj).trans ?_, fun g h d => ⟨h, ?_⟩, fun g ⟨_, a, ha, e⟩ => ?_⟩
  · rw [map_mul, map_mul, e, mul_add, add_mul, mul_one, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_smul, Matrix.smul_mul]
  · rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact Nat.pow_le_pow_right (Fact.out : l.Prime).pos (A.finrank_le.trans (by simp [Module.finrank_matrix]))
  · choose y hy using d
    have m := (hk (k + 1) k.le_succ).le ⟨show ϱ g - 1 ∈ _ from (show ϱ g - 1 = (l : ℤ_[l]) ^ (k + 1) • Matrix.of y from
      Matrix.ext hy) ▸ Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _) trivial,
      sub_mem (gAImpl g h) (map_one ϱ ▸ gAImpl 1 G₂.one_mem)⟩
    rw [Nat.add_sub_cancel_left, pow_one, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at m
    obtain ⟨a, ha, e⟩ := m
    exact ⟨a, ha.2, eq_add_of_sub_eq' e.symm⟩
  · obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 (ind _ (ξ ∘ₗ LinearMap.mulLeft _ (ϱ s)) (Ideal.span {ξ (ϱ (s * g₁))})
      (fun g h => Ideal.mem_span_singleton.2 (by simpa using natDegreeBound g h)) _ (iterateAttributeLe g₁ h₁ a ha))
    replace ht : ξ (ϱ (s * g₁) * a) = ξ (ϱ (s * g₁)) * t := by rw [← ht, ϱ.map_mul, mul_assoc]; rfl
    rw [ϱ.map_mul (s * g₁), e, mul_add, mul_one, Matrix.mul_smul, map_add, map_smul, ht, smul_eq_mul, mul_left_comm, ← mul_one_add]
    refine mul_ne_zero (ne_zero_of_dvd_ne_zero n₀ (natDegreeBound g₀ h₀)) fun z => (PadicInt.prime_p (p := l)).not_dvd_one ⟨-t, ?_⟩
    linear_combination z⟩
end PureShimura.E
namespace PureShimura.GaloisRepresentations
open Matrix NumberField Module
open L (MvPolynomialIsHomogeneousCondition)
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 subringInProof MatrixTranslateIsSymmPhaseCases)
open E (snocLast PushLamCondition canonicalHeights_3 CoreConditionGeneralPosition EqvSymCondition)
open SpecialClosureComplexity hiding valuationSubringInProof GeneralPositionImpl InjInjectivePadicValNatData
open AdicIndexBounds (Val matrixInProof_25 valuationSubringInProof subringInProof_5 matrixInProof_9 MemLineSpanInclData)
theorem existsCardSizedMatrix (hN : NumberFieldMvPolynomialCondition_2) (κ : Type) [Fintype κ] [DecidableEq κ] (l : ℕ) [Fact l.Prime] (d s : ℕ) :
    ∃ c ≤ l ^ ((Fintype.card κ + 1) ^ (s * d) * (Fintype.card κ + 1) ^ (s * d)), PureShimuraBounds.ValInvImpTheory.sizedMatrix κ l d s c := by
  have cardInProof_125 : ∀ (n l : ℕ) [Fact l.Prime] (i : ℚ_[l] →+* ℂ) (g : Matrix (Fin n) (Fin n) ℚ_[l]),
      (∀ a b, ‖(g - 1) a b‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) → IsUnit g → ∀ m : ℕ, 0 < m → g.map i ∈ Algebra.adjoin ℂ {g.map i ^ m} :=
    fun n l _ i g hg hu m hm => (hN n).2.2 (g.map i) m (hu.map (RingHom.mapMatrix i)) ((hN n).1 l i g hg) hm
  obtain ⟨c, hb, hc⟩ := E.existsPrime_5 (Fintype.card (Fin (s * d) → Option κ)) l
  refine ⟨c, by simpa using hb, ?_⟩
  intro G _ ϱ i Q G₂ g₀ hρ hG₂ hidx hQ
  have onePoint_30 : ‖(l : ℚ_[l])‖ ≤ 1 := by
    rw [Padic.norm_p]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt.le)
  have realInProof_32 : 0 < ‖(l : ℚ_[l])‖ := by
    rw [Padic.norm_p]
    have : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
    positivity
  have onePoint_34 : ‖(l : ℚ_[l])‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) onePoint_30
  have hNormLeX : ∀ g a b, ‖ϱ g a b‖ ≤ 1 := by
    intro g a b
    have : ϱ g a b = (ϱ g - 1) a b + (1 : Matrix κ κ ℚ_[l]) a b := by simp
    rw [this]
    exact (Padic.nonarchimedean _ _).trans (max_le ((hρ g a b).trans onePoint_34) (matrixLeOne_6 a b))
  let matrixInProof_974 : G → Matrix κ κ ℤ_[l] := fun g => Matrix.of fun a b => (⟨ϱ g a b, hNormLeX g a b⟩ : ℤ_[l])
  have hZ0 : ∀ g, (matrixInProof_974 g).map PadicInt.Coe.ringHom = ϱ g := fun g => by ext a b; rfl
  have hinj : Function.Injective (fun M : Matrix κ κ ℤ_[l] => M.map PadicInt.Coe.ringHom) :=
    Matrix.map_injective (fun x y h => Subtype.ext h)
  let matrixInProof_975 : G →* Matrix κ κ ℤ_[l] :=
    { toFun := matrixInProof_974
      map_one' := hinj (by
        show (matrixInProof_974 1).map _ = (1 : Matrix κ κ ℤ_[l]).map _
        rw [hZ0, map_one, Matrix.map_one _ (map_zero _) (map_one _)])
      map_mul' := fun g h => hinj (by
        show (matrixInProof_974 (g * h)).map _ = (matrixInProof_974 g * matrixInProof_974 h).map _
        rw [hZ0, map_mul, Matrix.map_mul, hZ0, hZ0]) }
  have hZImpl : ∀ g, (matrixInProof_975 g).map PadicInt.Coe.ringHom = ϱ g := hZ0
  let realInProof_38 : G →* _ := (matrixCard_5 κ (s * d) ℤ_[l]).comp matrixInProof_975
  let realInProof_96 : G →* Matrix _ _ ℂ := (i.comp PadicInt.Coe.ringHom).mapMatrix.toMonoidHom.comp realInProof_38
  have hPadicIntEqMul : ∀ g, (realInProof_38 g).map PadicInt.Coe.ringHom = matrixCard_5 κ (s * d) ℚ_[l] (ϱ g) := by
    intro g
    show (matrixCard_5 κ (s * d) ℤ_[l] (matrixInProof_975 g)).map _ = _
    rw [matrixCardIdentity_3, hZImpl]
  have continuousInProof_99 : ∀ g, realInProof_96 g = (matrixCard_5 κ (s * d) ℚ_[l] (ϱ g)).map i := by
    intro g
    show (realInProof_38 g).map (i.comp PadicInt.Coe.ringHom) = _
    rw [← hPadicIntEqMul, Matrix.map_map]
    rfl
  have hadj : ∀ g (m : ℕ), 0 < m → realInProof_96 g ∈ Algebra.adjoin ℂ {realInProof_96 g ^ m} := by
    intro g m hm
    rw [continuousInProof_99]
    refine cardInProof_125 _ l i _ (matrixCardLeR _ (by positivity) onePoint_34 (ϱ g) (hρ g)) ?_ m hm
    exact (Group.isUnit g).map ((matrixCard_5 κ (s * d) ℚ_[l]).comp ϱ)
  have comapAlgebraMap_11 : ∀ P : MvPolynomial (κ × κ) ℂ, P.totalDegree ≤ s * d → ∃ W : Fin _ → Fin _ → ℂ,
      ∀ g, MvPolynomial.eval (fun a => i (ϱ g a.1 a.2)) P = fullCondition_26 W (realInProof_96 g) := by
    intro P hP
    obtain ⟨w, hw⟩ := matrixConditionGtMvPolynomial (s * d) P hP
    refine ⟨fun P' Q' => w ((Fintype.equivFin _).symm P') ((Fintype.equivFin _).symm Q'), fun g => ?_⟩
    have h1 := hw ((ϱ g).map i)
    rw [continuousInProof_99, matrixCardIdentity_3]
    refine h1.trans ?_
    simp only [fullCondition_26]
    refine (Fintype.sum_equiv (Fintype.equivFin _) _ _ (fun p => ?_))
    refine (Fintype.sum_equiv (Fintype.equivFin _) _ _ (fun q => ?_))
    simp [matrixCard_5]
  have hdegImpl : ∀ S : Finset (Fin s), (∏ j ∈ S, Q j).totalDegree ≤ s * d := by
    intro S
    refine (MvPolynomial.totalDegree_finsetProd S Q).trans ?_
    refine (Finset.sum_le_card_nsmul S _ d (fun j _ => (hQ j).1)).trans ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right d ((Finset.card_le_univ S).trans (by simp))
  have binaryPolynomialLam : ∀ S : Finset (Fin s), ∃ g : G, ∀ j ∈ S, MvPolynomial.eval (fun a => i (ϱ g a.1 a.2)) (Q j) ≠ 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | insert j S hj ih =>
      obtain ⟨g, hg⟩ := ih
      obtain ⟨WF, hOverEqArithmetic⟩ := comapAlgebraMap_11 _ (hdegImpl S)
      have hFg : fullCondition_26 WF (realInProof_96 g) ≠ 0 := by
        rw [← hOverEqArithmetic, map_prod]
        exact Finset.prod_ne_zero_iff.mpr hg
      obtain ⟨g₁, -, N, M, hN1, -, hPowBound_4, -, -, hPowEqLeTrans_9⟩ := padicIntNeZero hc realInProof_38 i WF ⊤ g (by infer_instance)
        ⟨1, Subgroup.mem_top _, by rw [mul_one]; exact hFg⟩
      haveI := hN1
      have hNi : N.index ≠ 0 := by rwa [Subgroup.relIndex_top_right] at hPowBound_4
      obtain ⟨g', hg'⟩ := (hQ j).2
      obtain ⟨MulLeftRightNsmulMemTheory, hWLePow⟩ := comapAlgebraMap_11 (Q j) ((hQ j).1.trans (Nat.le_mul_of_pos_left d j.pos))
      have hex : ∃ h ∈ N, fullCondition_26 MulLeftRightNsmulMemTheory (realInProof_96 (g * g₁ * h)) ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        have := mulEqZero_33 realInProof_96 hadj MulLeftRightNsmulMemTheory N hNi (g * g₁) hcon ((g * g₁)⁻¹ * g')
        rw [mul_inv_cancel_left, ← hWLePow] at this
        exact hg' this
      obtain ⟨h, hh, hNeInProof⟩ := hex
      refine ⟨g * g₁ * h, fun j' hj' => ?_⟩
      rcases Finset.mem_insert.mp hj' with rfl | hMemFilterIdentity_6
      · rwa [hWLePow]
      · have h2 : MvPolynomial.eval (fun a => i (ϱ (g * g₁ * h) a.1 a.2)) (∏ j ∈ S, Q j) ≠ 0 := by
          rw [hOverEqArithmetic]
          exact hPowEqLeTrans_9 h hh
        rw [map_prod] at h2
        exact Finset.prod_ne_zero_iff.mp h2 j' hMemFilterIdentity_6
  obtain ⟨valuationLtIsAlgebraic, hgs⟩ := binaryPolynomialLam Finset.univ
  obtain ⟨WF, hOverEqArithmetic⟩ := comapAlgebraMap_11 _ (hdegImpl Finset.univ)
  haveI := hG₂
  have hGalEqBy : ∃ h₀ ∈ G₂, fullCondition_26 WF (realInProof_96 (g₀ * h₀)) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have := mulEqZero_33 realInProof_96 hadj WF G₂ hidx g₀ hcon (g₀⁻¹ * valuationLtIsAlgebraic)
    rw [mul_inv_cancel_left, ← hOverEqArithmetic, map_prod] at this
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => hgs j (Finset.mem_univ j)) this
  obtain ⟨g₁, hg₁, N, M, h1, h2, h3, h4, h5, h6Impl⟩ := padicIntNeZero hc realInProof_38 i WF G₂ g₀ hG₂ hGalEqBy
  refine ⟨g₁, hg₁, N, ‖(l : ℚ_[l])‖ ^ M, h1, h2, h3, h4, by positivity, ?_, ?_⟩
  · intro g hg finsuppSingle_53
    apply h5 g hg
    intro P Q'
    have valuationAlgebraMap_5 := matrixCardLeR (D := s * d) (‖(l : ℚ_[l])‖ ^ M) (by positivity) (pow_le_one₀ (norm_nonneg _) onePoint_30)
      (ϱ g) (fun a b => (finsuppSingle_53 a b).le) P Q'
    have hcoe : (((realInProof_38 g - 1) P Q' : ℤ_[l]) : ℚ_[l]) = (matrixCard_5 κ (s * d) ℚ_[l] (ϱ g) - 1) P Q' := by
      rw [← hPadicIntEqMul]
      by_cases h : P = Q' <;> simp [Matrix.one_apply, h] <;> rfl
    have key : ‖((realInProof_38 g - 1) P Q' : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(M : ℤ)) := by
      rw [PadicInt.norm_def, hcoe, _root_.zpow_neg, zpow_natCast, ← inv_pow, ← Padic.norm_p]
      exact valuationAlgebraMap_5
    exact Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow _ M).mp key)
  · intro g hg j
    have h' : MvPolynomial.eval (fun a => i (ϱ (g₀ * g₁ * g) a.1 a.2)) (∏ j ∈ Finset.univ, Q j) ≠ 0 := by
      rw [hOverEqArithmetic]
      exact h6Impl g hg
    rw [map_prod] at h'
    exact Finset.prod_ne_zero_iff.mp h' j (Finset.mem_univ j)
end PureShimura.GaloisRepresentations
namespace PureShimura.GaloisRepresentations.B
open Matrix NumberField Module L AdicIndexBounds.NormNatCastEqOneIffPadicTheory
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 subringInProof)
open E (snocLast PushLamCondition canonicalHeights_3 EqvSymCondition)
open SpecialClosureComplexity hiding valuationSubringInProof GeneralPositionImpl InjInjectivePadicValNatData
open AdicIndexBounds (Val matrixInProof_25 valuationSubringInProof subIffIdeal)
open InvariantKernel (matrixInProof_8)
open MvPolynomial (eval)
theorem indexIdentity_12 {c : ℕ} (h : PureShimuraBounds.ValInvImpTheory.primeSizedMatrix c) (fullCondition_65 : NumberFieldMatrixCondition) : ∀ (k : snocLast) [FiniteDimensional ℚ k] (A : Subgroup (matrixInProof_61 k)) (τ : matrixInProof_61 k) (r : ℕ),
    (∀ x ∈ A, τ * x * τ⁻¹ ∈ A) → 0 < r → submoduleInProof_28 A → ValuationSubringIdealCondition r (matrixInProof_61 k) → PrimeAlgebraicNumbersCondition r A → ∃ (p : ℕ) (v : MatrixSubmoduleArithmeticAction p), ∃ g ∈ A, ToMonoidHomUnderTheory.affineHeightIdeal v ∧ ¬ p ∣ r ∧
      v.σ = (τ * g).1 ∧ (p : ℝ) ≤ (A.index * finrank ℚ k + Real.log r + 2) ^ c := fun k _ A τ r n tendstoGtAtTop ⟨k', _, o⟩ u u' => by
  have := existsNumberFieldFinrank k
  obtain ⟨p, v, a, b, -, ⟨g, d, e⟩, f⟩ := h (A.map (matrixInProof_61 k).subtype) τ r ∅ ⟨k ⊔ k', inferInstance, fun σ m =>
    ⟨⟨σ, matrixBound_23 le_sup_left m⟩, o _ (matrixBound_23 le_sup_right m), rfl⟩⟩ (by rintro _ ⟨x, m, rfl⟩; exact ⟨_, n x m, rfl⟩) tendstoGtAtTop
    fun q O σ p n v i => ⟨⟨σ, u q O σ p n v i⟩, u' q O _ p n v i, rfl⟩
  exact ⟨p, v, g, d, a, b, (eq_inv_mul_iff_mul_eq.1 e).symm, by simpa [Subgroup.index_map_subtype, (fullCondition_65 k).1] using f⟩
theorem existsCharZeroIsAlgClosed_4 (ne : PureShimuraBounds.ValInvImpTheory.AddBoundEvalGtCondition) (oneLtValuation : NumberFieldMvPolynomialCondition_2) (log : EncArrCondition) (fullCondition_66 : CenLieCondition) (D : Dt) (l : ℕ) [Fact l.Prime] : ∃ c ≤ l ^ ((D.n + 1) ^ (D.n * (2 * D.n ^ 2)) * (D.n + 1) ^ (D.n * (2 * D.n ^ 2))),
    ∀ {C : D.BaseBaseIsAlgebraicYData} {k y} (R : PrimeMatrixLimTopData C k y) (i : ℚ_[l] →+* ℂ) (G G₂ : Subgroup (matrixInProof_61 k)), ∀ g₀ ∈ G, G ≤ K R (l ^ 2) → G₂ ≤ G →
      (∀ g ∈ G, ∀ x ∈ G₂, g * x * g⁻¹ ∈ G₂) → G₂.index ≠ 0 → ∃ g₁ ∈ G₂, ∃ N ≤ G₂, ∃ j, (∀ g ∈ G, ∀ x ∈ N, g * x * g⁻¹ ∈ N) ∧
        N.index ≤ c * G₂.index ∧ G₂ ⊓ K R (l ^ j) ≤ N ∧
        ∀ g ∈ N, ∀ ε, SubgroupCondition D ε → ∀ τ ∈ K R (l ^ 2), normedFieldEqNorm i ε (R.ϱ l τ) ≤ normedFieldEqNorm i ε (R.ϱ l (g₀ * g₁ * g)) := by
  obtain ⟨s, a, -⟩ := (fullCondition_66 D).2
  choose Q q1Impl q2Impl q3Impl using fun ε g => ne D.n ε g
  obtain ⟨c, hc, h⟩ := existsCardSizedMatrix oneLtValuation (Fin D.n) l (2 * D.n ^ 2) s.card
  refine ⟨c, hc.trans (by
    rw [Fintype.card_fin]; have := (Fact.out : l.Prime).pos; have := PureShimuraBounds.ValInvImpTheory.cardBound_187 a; gcongr <;> omega), fun {C k y} R i G G₂ g₀ m p p' nm ixImpl => ?_⟩
  have t : ∀ ε : s, ∃ g : G, ∀ τ ∈ K R (l ^ 2), normedFieldEqNorm i ε (R.ϱ l τ) ≤ normedFieldEqNorm i ε (R.ϱ l g) := fun ε => by
    obtain ⟨τ, u, v⟩ := existsBddAboveSSupMem (S := K R (l ^ 2)) (fun τ => normedFieldEqNorm i ε (R.ϱ l τ)) (fun _ => spectrumLeN _) ⟨1, one_mem _⟩
    obtain ⟨j, o, -, w⟩ := Subgroup.exists_pow_mem_of_index_ne_zero ixImpl τ
    exact ⟨⟨_, p' w⟩, fun τ' b => (v τ' b).trans (powIdentity_72 i oneLtValuation log u ((a ε).1 ε.2) o).ge⟩
  choose g t using t
  have : G₂.FiniteIndex := ⟨ixImpl⟩
  obtain ⟨g₁, a1, N, e, a2, a3, -, ackBound_2, e0, ackBound_3, a7⟩ := h G ((R.ϱ l).comp G.subtype) i
    (fun j => Q (s.equivFin.symm j) ((R.ϱ l (g (s.equivFin.symm j))).map i)) (G₂.subgroupOf G) ⟨g₀, m⟩ (fun g => primeAbel (p g.2))
    ⟨fun x b g => nm g g.2 x b⟩ Subgroup.FiniteIndex.index_ne_zero fun j => ⟨q1Impl _ _, g (s.equivFin.symm j), q2Impl _ ((R.ϱ l (g (s.equivFin.symm j))).map i)⟩
  obtain ⟨j, w⟩ := exists_pow_lt_of_lt_one e0 (Padic.norm_p_lt_one (p := l))
  refine ⟨g₁, a1, N.map G.subtype, ?_, j, ?_, ?_, fun x b => ⟨⟨x, p' b.1⟩, ackBound_3 _ b.1 fun u v => (primeAbel b.2 u v).trans_lt w, rfl⟩, ?_⟩
  · rintro _ ⟨x, b, rfl⟩; exact a3 b
  · rintro g b _ ⟨x, b', rfl⟩; exact ⟨_, a2.1 x b' ⟨g, b⟩, rfl⟩
  · rw [Subgroup.index_map_subtype, ← Subgroup.relIndex_mul_index a3, ← Subgroup.relIndex_mul_index p', mul_assoc]
    exact Nat.mul_le_mul_right _ ackBound_2
  · rintro _ ⟨x, b, rfl⟩ ε f τ u
    have := a7 x b (s.equivFin ⟨ε, (a ε).2 f⟩)
    simp only [Equiv.symm_apply_apply] at this
    exact (t ⟨ε, (a ε).2 f⟩ τ u).trans (q3Impl ε ((R.ϱ l (g ⟨ε, (a ε).2 f⟩)).map i) ((R.ϱ l (g₀ * g₁ * x)).map i) this)
end PureShimura.GaloisRepresentations.B
namespace PureShimura.GaloisRepresentations.B
open Matrix NumberField Module L AdicIndexBounds.NormNatCastEqOneIffPadicTheory
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 subringInProof)
open E (snocLast PushLamCondition canonicalHeights_3 EqvSymCondition)
open SpecialClosureComplexity hiding valuationSubringInProof GeneralPositionImpl InjInjectivePadicValNatData
open AdicIndexBounds (Val matrixInProof_25 valuationSubringInProof subIffIdeal)
open InvariantKernel (matrixInProof_8)
variable {S : EvenAevalIdentityValuationData}
theorem logPos_19 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) {D : Dt} (x : ∃ c ≤ submoduleInProof_30, ∃ n ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.evalGtSubgroupZMod S D c n) : ∃ c ≤ PureShimuraBounds.A 9 submoduleInProof_30, ∀ {y k η} (R : PrimeMatrixLimTopData (S.C D) k y) (N : ℕ) (X : ℝ), (S.C D).subalgebraInProof k y →
    (S.C D).DerivationMvPolynomialCondition k y η → 0 < N → finrank ℚ k + η + 2 ≤ X → N ≤ X ^ 4 → ∃ r : ℕ, 0 < r ∧ Real.log r ≤ X ^ c ∧
      ∀ j, PrimeAlgebraicNumbersCondition r (K R (N ^ j)) := by
  obtain ⟨c, _, n, _, h⟩ := x
  refine ⟨c + 4 * (n ^ 2 + 1) + 1, by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, fun {y k η} R N X a b inlInr_2 p q => ?_⟩
  obtain ⟨r, tendstoGtAtTop, r1, h⟩ := h y k η a b
  have := b.1
  have t : ∀ l ∈ N.primeFactors, 0 < l * Nat.card (GL (Fin n) (ZMod l)) ∧ l * Nat.card (GL (Fin n) (ZMod l)) ≤ l ^ (n ^ 2 + 1) :=
    fun l m => by
    have := Fact.mk (Nat.prime_of_mem_primeFactors m)
    exact ⟨mul_pos this.out.pos Nat.card_pos, pow_succ' l _ ▸ Nat.mul_le_mul_left _
      (cardEqPow_6 n l ▸ Nat.card_le_card_of_injective _ Units.val_injective)⟩
  have o := Finset.prod_pos fun l m => (t l m).1
  refine ⟨_, mul_pos tendstoGtAtTop o, ?_, fun j q O σ u v w i => (R.ex σ).elim fun γ m => (expSymIff (pow_pos inlInr_2 j) m).2 (h _ q O σ γ (pow_pos inlInr_2 j) u
    (mt (·.mul_right _) v) (fun l f g => mt (fun d => (d.trans (Finset.dvd_prod_of_mem (a := l) (fun l => l * Nat.card (GL (Fin n) (ZMod l))) (Nat.mem_primeFactors.2
      ⟨f, f.dvd_of_dvd_pow g, inlInr_2.ne'⟩))).mul_left _) v) w (fun a b c => i a c b) (matrixIff_2.1 σ.2) m)⟩
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  refine addLePow_6 (le_trans (by simp; positivity) p) (r1.trans (pow_le_pow_left₀ (by positivity) p c))
    ((Real.log_le_self (by positivity)).trans (le_trans ?_ (powMulPowLePowLeft q _)))
  exact_mod_cast (Finset.prod_le_prod fun l m => (t l m).2).trans (by
    rw [Finset.prod_pow]; exact Nat.pow_le_pow_left (Nat.le_of_dvd inlInr_2 N.prod_primeFactors_dvd) _)
theorem expPos {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) {a a' n n' b b' c : ℕ} (_ : a ≤ PureShimuraBounds.A 9 submoduleInProof_30) (_ : a' ≤ PureShimuraBounds.A 9 submoduleInProof_30) (_ : n ≤ PureShimuraBounds.A 9 submoduleInProof_30) (_ : n' ≤ PureShimuraBounds.A 9 submoduleInProof_30)
    (_ : b ≤ PureShimuraBounds.A 9 submoduleInProof_30) (_ : b' ≤ PureShimuraBounds.A 9 submoduleInProof_30) (_ : c ≤ submoduleInProof_30) : ∃ e ≤ PureShimuraBounds.A 29 submoduleInProof_30, ∀ X I d N s t t' : ℝ, 2 ≤ X → 0 ≤ I → 0 ≤ d → 0 ≤ N → 0 ≤ s + (t + t') → d ≤ X ^ 1 → N ≤ X ^ 4 →
    s ≤ X ^ 1 → t ≤ X ^ b → t' ≤ X ^ b' → I ≤ a' * (a * (N ^ n * N ^ n')) → (I * d + (s + (t + t')) + 2) ^ c ≤ X ^ e :=
  ⟨_, by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, fun _ _ _ _ _ _ _ x _ _ _ _ d N s t t' I => powMulPowLePowLeft (addLePow_6 x (addLePow_6 x (powAddMulLeMul x (I.trans (powAddMulLeMul x (powBoundInProof_41 x a') (powAddMulLeMul x (powBoundInProof_41 x a)
    (powAddMulLeMul x (powMulPowLePowLeft N n) (powMulPowLePowLeft N n'))))) d) (addLePow_6 x s (addLePow_6 x t t'))) (x.trans_eq (pow_one _).symm)) c⟩
theorem existsSubmodule_10 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (chartAtEqFderiv : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.primeSizedMatrix c) (fullCondition_65 : NumberFieldMatrixCondition) (ne : PureShimuraBounds.ValInvImpTheory.AddBoundEvalGtCondition) (oneLtValuation : NumberFieldMvPolynomialCondition_2) (log : EncArrCondition) (fullCondition_66 : CenLieCondition) {D D' : Dt}
    (hn : D.n ≤ submoduleInProof_30) (hn' : D'.n ≤ submoduleInProof_30) (s : ∃ c ≤ submoduleInProof_30, ∃ n ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.evalGtSubgroupZMod S D c n) (s' : ∃ c ≤ submoduleInProof_30, ∃ n ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.evalGtSubgroupZMod S D' c n) :
    ∃ c ≤ PureShimuraBounds.A 29 submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.sizedMatrixEvalGt_2 S D D' c := by
  obtain ⟨a, ha, st⟩ := existsCharZeroIsAlgClosed_4 ne oneLtValuation log fullCondition_66 D 3
  obtain ⟨a', ha', st'⟩ := existsCharZeroIsAlgClosed_4 ne oneLtValuation log fullCondition_66 D' 3
  obtain ⟨b, hb, zMod_10⟩ := logPos_19 factorialBoundIdentity s
  obtain ⟨b', hb', hPrimRed⟩ := logPos_19 factorialBoundIdentity s'
  obtain ⟨c, hc, pl⟩ := chartAtEqFderiv
  replace pl := indexIdentity_12 pl fullCondition_65
  obtain ⟨e, he, h⟩ := expPos factorialBoundIdentity (n := D.n ^ 2) (n' := D'.n ^ 2) (ha.trans (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity)) (ha'.trans (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity)) (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity) (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity) hb hb' hc
  refine ⟨e, he, fun y y' k η R R' i N r g₀ h1 h2 h3 h4 inlInr_2 tendstoGtAtTop u m m' => ?_⟩
  have := h1.2.1
  have hValuePos_3 := h2.1
  have analyticAtInProof := Real.log_natCast_nonneg r
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast inlInr_2
  have d0 : (0 : ℝ) ≤ finrank ℚ k := by positivity
  have M0 : 0 < 3 ^ 2 * N := by positivity
  generalize hX : finrank ℚ k + η + N + Real.log r + 2 = X
  have powBoundInProof_2 : 3 ≤ X := by linarith
  have powBoundInProof_3 : ((3 ^ 2 * N : ℕ) : ℝ) ≤ X ^ 4 := by
    push_cast; exact powAddMulLeMul (e := 2) (f := 2) (by linarith) (by nlinarith) (by nlinarith)
  obtain ⟨t, t0, t1, t2⟩ := zMod_10 R _ X h1 h2 M0 (by linarith) powBoundInProof_3
  obtain ⟨t', t3Impl, univPiFinset, ltOfLeOfNeSubAddCancel⟩ := hPrimRed R' _ X h3 h4 M0 (by linarith) powBoundInProof_3
  have le : K R (3 ^ 2 * N) ⊓ K R' (3 ^ 2 * N) ≤ K R (3 ^ 2) ⊓ K R' (3 ^ 2) := inf_le_inf (monotoneLe_2 (dvd_mul_right _ _)) (monotoneLe_2 (dvd_mul_right _ _))
  have op := fun j => (submoduleInProof_221 R (pow_pos M0 j)).degreeOfLeN (submoduleInProof_221 R' (pow_pos M0 j))
  have ddImpl : ∀ j j', j ≤ j' → 3 ^ j ∣ (3 ^ 2 * N) ^ j' := fun j j' f => pow_dvd_pow_of_dvd_of_le ((dvd_pow_self 3 two_ne_zero).mul_right N) f
  obtain ⟨g₁, a1, A, a2, j, a3, a4Impl, ackBound_2, ackBound_3⟩ := st R i _ _ g₀ (show g₀ ∈ K R (3 ^ 2) ⊓ K R' (3 ^ 2) from ⟨m, m'⟩) inf_le_left le
    (fun g _ x b => Subgroup.Normal.conj_mem inferInstance x b g) (Subgroup.index_inf_ne_zero (indexDistinct R M0).1 (indexDistinct R' M0).1)
  have s1 : ∀ j', K R ((3 ^ 2 * N) ^ (j + j' + 1)) ⊓ K R' ((3 ^ 2 * N) ^ (j + j' + 1)) ≤ A := fun j' => le_trans (le_inf (inf_le_inf
    (monotoneLe_2 (dvd_pow_self _ (by omega))) (monotoneLe_2 (dvd_pow_self _ (by omega)))) (inf_le_left.trans (monotoneLe_2 (ddImpl _ _ (by omega))))) ackBound_2
  have m1 := mul_mem (show g₀ ∈ K R (3 ^ 2) ⊓ K R' (3 ^ 2) from ⟨m, m'⟩) (le a1)
  obtain ⟨g₂, b1Impl, B, b2Impl, j', b3Impl, b4Impl, pointSubmoduleLePow, phiInProof⟩ := st' R' i _ A _ m1 inf_le_right (a2.trans le) a3 (((op _).mono (s1 0)).comapDistinct fullCondition_65)
  have s2 := (le_inf (s1 j') (inf_le_right.trans (monotoneLe_2 (ddImpl j' _ (by omega))))).trans pointSubmoduleLePow
  obtain ⟨p, v, g, c1, c2, c3Impl, ofNatCond, ofNatCond_2⟩ := pl k B (g₀ * g₁ * g₂) (r * (t * t')) (b3Impl _ (mul_mem m1 (le (a2 b1Impl)))) (by positivity)
    ((op _).mono s2) (finiteDimensionalMatrix u (dvd_mul_right _ _)) fun q O σ a b c d => s2 ⟨t2 _ q O σ a (mt (fun f => (f.mul_right _).mul_left _) b) c d,
      ltOfLeOfNeSubAddCancel _ q O σ a (mt (fun f => (f.mul_left _).mul_left _) b) c d⟩
  have prodEqMul := mul_mem b1Impl (b2Impl c1)
  have maxLeMaxRightMap := mul_mem m1 (le (a2 prodEqMul))
  have modelInProof : g₀⁻¹ * (g₀ * g₁ * g₂ * g) ∈ K R (3 ^ 2 * N) ⊓ K R' (3 ^ 2 * N) := by simpa only [mul_assoc, inv_mul_cancel_left] using mul_mem a1 (a2 prodEqMul)
  rw [← mul_assoc] at maxLeMaxRightMap
  refine ⟨p, v, _, c2, ofNatCond, mt (·.mul_right _) c3Impl, ⟨maxLeMaxRightMap.1, mul_assoc _ g₂ g ▸ ackBound_3 _ prodEqMul⟩, ⟨maxLeMaxRightMap.2, phiInProof g c1⟩,
    mulIff_12.2 (monotoneLe_2 (dvd_mul_left _ _) modelInProof.1), mulIff_12.2 (monotoneLe_2 (dvd_mul_left _ _) modelInProof.2), ofNatCond_2.trans ?_⟩
  rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  refine h X _ _ _ _ _ _ (by linarith) (by positivity) d0 (by positivity) (by positivity) (by linarith) powBoundInProof_3 (by linarith) t1 univPiFinset ?_
  exact_mod_cast b4Impl.trans (Nat.mul_le_mul_left _ (a4Impl.trans (Nat.mul_le_mul_left _
    (Subgroup.index_inf_le.trans (Nat.mul_le_mul (indexDistinct R M0).2 (indexDistinct R' M0).2)))))
end PureShimura.GaloisRepresentations.B
namespace PureShimura.GaloisRepresentations.B
open Matrix NumberField Module L AdicIndexBounds.NormNatCastEqOneIffPadicTheory
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 subringInProof)
open E (snocLast PushLamCondition canonicalHeights_3 EqvSymCondition)
open SpecialClosureComplexity hiding valuationSubringInProof GeneralPositionImpl InjInjectivePadicValNatData
open AdicIndexBounds (Val matrixInProof_25 valuationSubringInProof subIffIdeal)
open InvariantKernel (matrixInProof_8)
open Filter Topology
variable {S : EvenAevalIdentityValuationData}
theorem existsSubmodule_40 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (dimInProof_2 : F.LieValuationPrimesCondition) (valuationBound : NormedFieldCharZeroCondition) (oneLtValuation : NumberFieldMvPolynomialCondition_2) (log : EncArrCondition) (fullCondition_66 : CenLieCondition) (submoduleBound_3 : MatrixPrimeCondition) (commuteRefl : ValuationConditionLieCondition) (idealMvPolynomial : ValuationPrimesAevalIdentity_2)
    (extInProof_123 : Ext S → SubmoduleSubalgebraCondition_5 S) (x : Ext S) (rk : SubalgebraPrimeCondition_2 S) {D U₀} (s : Top.SubmoduleForAllDataCondition D U₀) {r₀ : ℕ} [Fact r₀.Prime] (r2 : 2 < r₀)
    (factorialBound : ∀ y ∈ D.X, y ∈ submoduleInProof_2 U₀ → MulFinTwoEtaFinTwoTheory.subringInProof_5 D r₀ y) {c c' ζ} (_ : c' ≤ submoduleInProof_30) (prodEqZero : PureShimuraBounds.ValInvImpTheory.IsAlgebraicSubringCondition_3 S D r₀ c c' ζ) (valuationLtOne : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.primeInProof_7 S D c)
    (id : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.sizedMatrixEvalGt_3 D c) : ∃ c ≤ PureShimuraBounds.A 12 submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.sizedMatrixEvalGt S D U₀ c r₀ ζ := by
  obtain ⟨c0, az, prodEqZero⟩ := prodEqZero
  obtain ⟨c₁, _, valuationLtOne⟩ := valuationLtOne
  obtain ⟨c₂, _, id⟩ := id
  refine ⟨c₁ + (c' + 3).factorial + 1 + (c' + c' + 1 + 1 + 1) * c₂, by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, by omega, az, fun y hy k η R hi hh hz => ?_⟩
  obtain ⟨r, tendstoGtAtTop, r1, valuationLtOne⟩ := valuationLtOne y k η hi hh
  have x2Impl : (2 : ℝ) ≤ finrank ℚ k + η + 2 := by have := hh.1; simp; positivity
  refine ⟨r * (c' + 3).factorial, by positivity, ?_, fun p w σ i b2Impl b4Impl b3Impl m top => ?_⟩
  · rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    exact (addLePow_6 x2Impl r1 ((Real.log_le_self (by positivity)).trans (powBoundInProof_41 x2Impl _))).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _))
  have p3Impl := cLtP w b3Impl (dvd_mul_left _ _)
  obtain ⟨γ, mk⟩ := R.ex σ
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, prodEqZero, -, ce, -⟩ := prodEqZero p w y γ b2Impl (factorialBound y hi.1 hy) ((expSymIff (R := R) (by omega) mk).1 m) (by omega)
    (b4Impl ▸ matrixIff_2.1 σ.2 _ hz) (valuationLtOne p w (mt (·.mul_right _) b3Impl) (b4Impl ▸ matrixIff_2.1 σ.2)) (b4Impl ▸ mk)
  obtain ⟨θ, e1, e2, e3Impl, ⟨N, n1, j, n2Impl⟩, N', toNNRealSubmodule, powBoundInProof_3, addLePow⟩ := ce x.ar.1
  obtain ⟨pairIdentity, -, d1, d2, ⟨_, -, d3⟩, -⟩ := prodEqZero.frob
  have subringInProof_8 : matrixInProof_4 δ *ᵥ z = z := submoduleIff (W := (matrixInProof_4 δ).mulVecLin.eqLocus .id).2 (fun a h => (matrixIdentity_8 δ a).trans (congrArg isAdicCompleteIdeal (d2 a h))) prodEqZero.tor.1.2.2
  obtain ⟨sep, d, d0, dl, id⟩ := id z prodEqZero.tor.1.1 θ N N' (p ^ j) e3Impl.1 (Algebra.commute_of_mem_adjoin_singleton_of_commute
    (kMembership (Rat.castHom ℝ) e1) ((mapMatrixInProof (Rat.castHom ℝ) d1.1 z).trans (congrArg (ad D.L ℝ · * _) subringInProof_8)).symm).eq.symm
    (fun ω h => (Algebra.commute_of_mem_adjoin_singleton_of_commute e1 ((fullCondition_66 D).1 𝔱 δ (Submodule.ext fun b =>
      cenIff.trans (prodEqZero.tor.2.1 b).symm) ⟨(isUnit_iff_isUnit_det _).2 d3.2.1.isUnit, d1.1⟩ d2 ω h).symm).eq.symm) n2Impl powBoundInProof_3 addLePow
  have t := submoduleBound_3 D _ k y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk prodEqZero
  obtain ⟨W', -, submoduleInProof_20, hValuationEqMax, mvPolynomialEval, -⟩ := t 3 (by omega)
  refine ⟨d, (dl.trans ?_).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)), d0, fun l _ v a o logLeNatAbs => ?_⟩
  · have p2 : (2 : ℝ) ≤ p := by exact_mod_cast (by omega : 2 ≤ p)
    exact_mod_cast powMulPowLePowLeft (addLePow_6 p2 (addLePow_6 p2 (show (N : ℝ) ≤ p ^ c' by exact_mod_cast n1) (show (N' : ℝ) ≤ p ^ c' by exact_mod_cast toNNRealSubmodule))
      (p2.trans_eq (pow_one _).symm)) c₂
  obtain ⟨W, -, w1Impl, w2Impl, submoduleExpSym, -⟩ := t l o
  have u := w1Impl.1.1.map v.κ.mapMatrix
  obtain ⟨A, a1, a2⟩ : ∃ A ∈ Algebra.adjoin ℂ {matrixInProof_8 θ}, SemiconjBy (W.map v.κ) A (ad D.L ℂ (v.κ ∘ a)) := by
    obtain ⟨a, q, -, hSupportMonomialIdentity_2, rfl⟩ := qNeSubmodule log logLeNatAbs (mul_pos c0 pairIdentity)
    rw [← algebraMapIdentity_2, matrixMapSmulEq]
    refine semiconjByMembership ?_ _ (kMembership v.κ (Subalgebra.smul_mem _ ((log _ _ l _ ⟨_, D.mem⟩ (isNonarchimedeanFactorial R l _)).2 a hSupportMonomialIdentity_2).1 q))
    rintro _ rfl
    refine ⟨matrixInProof_8 δ ^ f, pow_mem (kMembership (Rat.castHom ℂ) e2) f, ?_⟩
    rw [← canonicalHeightsEqMatrix v.κ, ← Matrix.map_pow, map_pow]
    exact SemiconjBy.map submoduleExpSym v.κ.mapMatrix
  refine ⟨fun π m e => ?_, fun U ex => idealMvPolynomial D U y _ (commuteRefl D U y ex.1).1 (integralBoundIff_4.2 (Submodule.span_mono (Set.image_mono (subDepLeAevalIdentity dimInProof_2 ex.1 ex.2.1))
    (integralBoundIff_4.1 (normalizerIffMul.2 (vMembership_7 (mvPolynomialIffMatrix (polynomialEqMatrix R mk) (x.prodEqZero.2.2.2.2.1 D σ y γ _ mk (subDep_2 hi.1)) v.κ) (algebraMapIdentity_2 v.κ a ▸ kMembership v.κ
      ((log _ _ l _ ⟨_, D.mem⟩ (isNonarchimedeanFactorial R l σ)).2 a logLeNatAbs).1)))))) (minpolySeparable_5 (sep.map (f := Rat.castHom ℂ)) ((aevalIdentity_47 (Rat.castHom ℂ) θ _).symm.trans
        (by rw [minpoly.aeval]; simp)) a1 u a2) fun ε e b q => (addLeM_2 valuationBound log fullCondition_66 v e (fun τ => extInProof_123 x D U₀ s y hy k η R i σ hi hh top l v ε τ e)
          (rk D y k U hi ex l) logLeNatAbs b q).trans ?_⟩
  · obtain ⟨π', m', e'⟩ := semiconjByMembership (W := W.map v.κ) (𝒜 := vanishingIdealIff D (matrixInProof_8 θ)) (by
      rintro _ (rfl | ⟨ω, h, rfl⟩)
      exacts [⟨A, Algebra.adjoin_mono (by simp) a1, a2⟩, ⟨_, Algebra.subset_adjoin (.inr ⟨ω, h, rfl⟩), (commuteMatrix_3 v.κ w2Impl ω h).symm⟩]) π m
    have := (matrixInProof_25.mul (A := W.map v.κ) (fun a b => (v.nm _).trans_le (w1Impl.2.1 a b)) (id v.toVal (by
      rw [← map_natCast v.κ, v.nm]; exact Padic.norm_natCast_eq_one_iff.2 (((Nat.coprime_primes Fact.out w.hp.1).2 o).pow_right j)) π' m'
      (u.mul_left_cancel ((e'.mul_right e').eq.trans (by rw [e]; exact e'.eq.symm)))) one_pos.le one_pos.le).mul (B := W⁻¹.map v.κ)
      (fun a b => (v.nm _).trans_le (w1Impl.2.2 a b)) (by positivity) one_pos.le
    rwa [mul_one, mul_one, mul_smul_comm, e'.eq, smul_mul_assoc, mul_assoc, ← Matrix.map_mul,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 w1Impl.1.1), Matrix.map_one _ (map_zero _) (map_one _), mul_one] at this
  obtain ⟨m, o, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (indexDistinct R (pow_pos (Fact.out : l.Prime).pos 2)).1 (σ ^ (c * f))
  have o' := mul_pos (mul_pos c0 pairIdentity) o
  rw [← pow_mul] at h
  rw [← powIdentity_72 i oneLtValuation log (show σ ∈ K R (3 ^ 2) from top.1) e o', powEqMatrix_2 i fullCondition_66 submoduleInProof_20 hValuationEqMax mvPolynomialEval e, ← powEqMatrix_2 v.κ fullCondition_66 w1Impl w2Impl submoduleExpSym e]
  obtain ⟨a', q, q0, hSupportMonomialIdentity_2, e'⟩ := qNeSubmodule log logLeNatAbs o'
  refine spectrumBound D.mem (algebraMapIdentity_2 v.κ a ▸ kMembership v.κ (Algebra.adjoin_le ?_ (adjoinMembership_8 log h hSupportMonomialIdentity_2))) (mapMatrixInProof _ (isNonarchimedeanFactorial R l _).1.2)
    ((isNonarchimedeanFactorial R l _).1.1.map v.κ.mapMatrix) e.1 (e.2.1 _)
  rintro _ rfl
  rw [← (inv_smul_eq_iff₀ q0).2 e', matrixMapSmulEq]
  exact Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton _ _) _
end PureShimura.GaloisRepresentations.B
