import P.SiegelModularVarieties.UniformOptimalBounds.UnivDimCondition
import P.SiegelModularVarieties.UniformOptimalBounds.GeneralPosition
import P.SiegelModularVarieties.UniformOptimalBounds.AMemAlgebraicClosure
import P.SiegelModularVarieties.UniformOptimalBounds.TermSubfieldInProof
import P.SiegelModularVarieties.UniformOptimalBounds.MulVecIdentity

set_option autoImplicit false
noncomputable section
namespace SiegelOptimalBounds.SubmoduleCondition_4
open SiegelModularVarieties.F SiegelOptimalBounds.IntermediateFieldAdjoinCondition SiegelOptimalBounds.subalgebraInProof_13 MvPolynomial IntermediateField
open SiegelModularVarieties (IdealIndRenameBindData)

def AlgebraicIndependentGeneralCondition (D : ℕ) (K : Subfield ℂ) : Prop := ∃ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t ∧ (∀ i, t i ∈ K) ∧
  GeneralPositionImpl (adjoin ℚ (Set.range t)) D K
def subfieldInProof (K : Subfield ℂ) : Subfield ℂ := (algebraicClosure K ℂ).toSubfield
def EsImpl (K : Subfield ℂ) (ζ : ℂ) {w : ℕ} (s : Fin w → ℂ) : Subfield ℂ := Subfield.closure (K ∪ {ζ} ∪ Set.range s)

variable {D z w : ℕ} {K : Subfield ℂ} {ζ : ℂ}

theorem AlgebraicIndependentGeneralCondition.countableInProof_3 (h : AlgebraicIndependentGeneralCondition D K) : Countable K := by
  obtain ⟨r, t, -, -, L, h1, -, h3⟩ := h
  have : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (adjoin ℚ (Set.range t)) L).trans
    (max_le ((cardinalMk_adjoin_le _ _).trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)) le_rfl))
  exact (Set.inclusion_injective h3).countable
theorem AlgebraicIndependentGeneralCondition.aIdentity (h : AlgebraicIndependentGeneralCondition D K) : 0 < D := by
  obtain ⟨r, t, -, -, L, h1, h2, -⟩ := h
  exact Module.finrank_pos.trans_le h2
theorem subfieldInclusion : (K : Set ℂ) ⊆ subfieldInProof K := fun x hx => mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, hx⟩ : K))
theorem kBound_6 (s : Fin w → ℂ) : K ≤ EsImpl K ζ s := fun _ h => Subfield.subset_closure (.inl (.inl h))
theorem subfieldSubsetClosureMem (s : Fin w → ℂ) (i) : s i ∈ EsImpl K ζ s := Subfield.subset_closure (.inr ⟨i, rfl⟩)
theorem countableInProof_8 [Countable K] (s : Fin w → ℂ) : Countable (EsImpl K ζ s) := by
  have : Countable ((K : Set ℂ) ∪ {ζ} ∪ Set.range s : Set ℂ) :=
    (((Set.countable_coe_iff.1 ‹_›).union (Set.countable_singleton _)).union (Set.countable_range s)).to_subtype
  exact Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
theorem algebraicIndependentIff_6 {s : Fin w → ℂ} : AlgebraicIndependent (subfieldInProof K) s ↔ AlgebraicIndependent K s :=
  ⟨fun h => AlgebraicIndependent.restrictScalars (algebraMap K (algebraicClosure K ℂ)).injective
    (show AlgebraicIndependent (algebraicClosure K ℂ) s from h), fun h => h.algebraicClosure⟩

theorem generalPosition_5 (hz : 0 < z) (hζ : ζ ^ z = 1) (A : Type) [Field A] [Algebra A ℂ] (s : Fin w → ℂ)
    (h : ∀ L : IntermediateField A ℂ, (K : Set ℂ) ⊆ L ∧ ∀ i, s i ∈ L) : GeneralPositionImpl A z (EsImpl K ζ s) := by
  obtain ⟨L, h1, h2, h3⟩ := generalPosition (A := A) hz hζ
  refine ⟨L, h1, h2, (Subfield.closure_le (t := L.toSubfield)).2 (Set.union_subset (Set.union_subset (h L).1 h3) ?_)⟩
  rintro _ ⟨i, rfl⟩
  exact (h L).2 i

theorem generalPosition_7 {A : Type} [Field A] [Algebra A ℂ] {E : Subfield ℂ} {n d : ℕ} {B : Set ℂ} (h : GeneralPositionImpl A n E) (h' : GeneralPositionImpl E d B) :
    GeneralPositionImpl A (n * d) B := h.trans fun _ hL => h'.over fun a => ⟨⟨a, hL a.2⟩, rfl⟩

theorem existsAlgebraicIndependentGeneral (hK : AlgebraicIndependentGeneralCondition D K) (hz : 0 < z) (hζ : ζ ^ z = 1) {s : Fin w → ℂ} (hs : AlgebraicIndependent K s) :
    ∃ (r : ℕ) (b : Fin r → ℂ), AlgebraicIndependent ℚ b ∧ GeneralPositionImpl (adjoin ℚ (Set.range b)) (D * z) (EsImpl K ζ s) := by
  obtain ⟨r, t, ht, htKImpl, hG⟩ := hK
  have hle : Algebra.adjoin ℚ (Set.range t) ≤ (K.toIntermediateField fun q => by simp).toSubalgebra :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact htKImpl i)
  letI : Algebra (Algebra.adjoin ℚ (Set.range t)) K :=
    ((algebraMap (Algebra.adjoin ℚ (Set.range t)) ℂ).codRestrict K fun a => hle a.2).toAlgebra
  haveI : IsScalarTower (Algebra.adjoin ℚ (Set.range t)) K ℂ := .of_algebraMap_eq fun _ => rfl
  have hi := AlgebraicIndependent.sumElim_iff.2
    ⟨ht, AlgebraicIndependent.restrictScalars (K := K) (fun a b h => Subtype.ext (congrArg (fun x : K => (x : ℂ)) h)) hs⟩
  refine ⟨_, Sum.elim s t ∘ finSumFinEquiv.symm, hi.comp _ (Equiv.injective _), ?_⟩
  rw [(Equiv.surjective _).range_comp, Set.Sum.elim_range]
  refine (hG.over fun a => ⟨⟨a, adjoin.mono _ _ _ Set.subset_union_right a.2⟩, rfl⟩).trans fun L hL =>
    generalPosition_5 hz hζ L s fun L' => ⟨fun a ha => L'.algebraMap_mem ⟨a, hL ha⟩, fun i => L'.algebraMap_mem
      ⟨s i, L.algebraMap_mem ⟨s i, subset_adjoin _ _ (.inl ⟨i, rfl⟩)⟩⟩⟩

section
variable {κ : Type}
theorem mulSmulInvSmulSmul {a b y z : κ → ℂ} (hy : IdealIndRenameBindData a y) (hz : IdealIndRenameBindData b z) (hyz : IdealIndRenameBindData y z) : IdealIndRenameBindData a b := by
  obtain ⟨s, hs, rfl⟩ := hy
  obtain ⟨t, ht, rfl⟩ := hz
  obtain ⟨u, hu, h⟩ := hyz
  exact ⟨t⁻¹ * u * s, by simp [hs, ht, hu], by rw [mul_smul, mul_smul, ← h, inv_smul_smul₀ ht]⟩
theorem mulDivMulLeft {E : Subfield ℂ} {d : ℕ} {x y : κ → ℂ} (h : IntermediateFieldFiniteDimensional E d x) (hp : IdealIndRenameBindData x y) : IntermediateFieldFiniteDimensional E d y := by
  obtain ⟨s, hs, rfl⟩ := hp
  exact TorCondition.torCondition (fun a b => mul_div_mul_left _ _ hs) h
end

variable (f : subgroupRingAut) {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} {subMembershipSubalgebra : Set A → Prop}
  {sp : A → Set A} {EncArrTopEncData : Set A → ℕ → Prop} (hM : ModelInProof X θ 𝒯) (hS : Spec X θ subMembershipSubalgebra sp EncArrTopEncData ζ) (hz : 0 < z) (hζ : ζ ^ z = 1)
  (hK : AlgebraicIndependentGeneralCondition D K) {δ : ℕ} {V : Set A} (hV : MvPolynomialEvalCondition_5 X θ K δ V)
include f hM

theorem dimBound {W : Set A} (hW : Subvariety X (isHomogeneousIdentity θ) W) : dim X (isHomogeneousIdentity θ) W ≤ Fintype.card κ := by
  obtain ⟨τ, hτ⟩ := hW.2.1
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (hM.ne τ (by obtain ⟨T, -, rfl⟩ := hW.1; exact hτ.1))
  rw [(f.coeffX_2 A κ X θ 𝒯 hM).2 W c hW ⟨τ, hτ, hc⟩]
  exact (f.submoduleMatrix_25 κ _ (((f.coeffX_3 A κ X θ 𝒯 hM).2 c).1 W hW ⟨τ, hτ, hc⟩).1).2.1

include hS hK hV
theorem algebraMapMemPolynomial {W : Set A} (hW : Optimal X (isHomogeneousIdentity θ) subMembershipSubalgebra V W) : ∃ p ∈ X, detLog X θ (subfieldInProof K) p = W := by
  have := hK.countableInProof_3
  have hac := isAlgClosedAlgebraicClosure K
  have hN := f.submoduleMatrix_13 A X (isHomogeneousIdentity θ) (f.coeffX_2 A κ X θ 𝒯 hM).1
  obtain ⟨p, hpW, hLocIdentity⟩ := (f.binaryPolynomial A κ X θ 𝒯 hM).1 W (subfieldInProof K) hW.1 (Set.countable_coe_iff.mp (countableAlgebraicClosure K))
  have hpX : p ∈ X := (hLocIdentity hpW).1
  have hsub := ((f.binaryPolynomial A κ X θ 𝒯 hM).2 (hS.sub X hS.top).2 (subfieldInProof K) hac p hpX).1
  have hdimLe := ((f.subIff_5 A κ X θ 𝒯 subMembershipSubalgebra sp EncArrTopEncData ζ hM hS).2.1 (subfieldInProof K) hac p hpX).2
  refine ⟨p, hpX, by_contra fun hNeInProof => ?_⟩
  have hlt : W ⊂ detLog X θ (subfieldInProof K) p := lt_of_le_of_ne hLocIdentity (Ne.symm hNeInProof)
  have h1 := hW.2.2 _ hsub hlt fun τ hτ => by
    obtain ⟨T, hT, hNormLeT_2⟩ := hV.nontrivialTensorProduct subfieldInclusion
    have hp := hW.2.1 hpW
    rw [hNormLeT_2] at hp ⊢
    exact ⟨hτ.1, fun f hf => hτ.2 f (hT hf) (hp.2 f hf)⟩
  have h4 := (hN.2.2.2.2 W hW.1).2 _ hsub hlt
  rw [hdimLe W hpW hLocIdentity, hdimLe _ (hLocIdentity hpW) subset_rfl] at h1
  omega

variable {b n C d₀ : ℕ} (hb : 0 < b) (hX : ∀ d, ∀ p ∈ X, IntermediateFieldFiniteDimensional ⊥ d (θ p) → ∃ N ≤ b * d ^ b, EncArrTopEncData (sp p) N)
  (hO : UnivDimCondition X θ sp EncArrTopEncData (δ + 1) n C) (hd : ∀ d, d ^ n ≤ C ^ n * (b * (D * z * d) ^ b) → d ≤ d₀)
include hz hζ hb hX hO hd

theorem valuationIdentity_4 {p : A} (hp : p ∈ X) (hW : Optimal X (isHomogeneousIdentity θ) subMembershipSubalgebra V (detLog X θ (subfieldInProof K) p)) (hw : dim X (isHomogeneousIdentity θ) (detLog X θ (subfieldInProof K) p) = w)
    {c₀ : κ} (hc : θ p c₀ ≠ 0) {j : Fin w → κ} {s : Fin w → ℂ} (hj : totalDegreeEqAeval θ c₀ p ∘ j = s) (hs : AlgebraicIndependent K s) :
    p ∈ {τ ∈ V | ∀ i, θ τ (j i) = s i * θ τ c₀} ∧ ¬ ClosedConditionDimCondition X θ sp {τ ∈ V | ∀ i, θ τ (j i) = s i * θ τ c₀} p ∧
      IntermediateFieldFiniteDimensional (EsImpl K ζ s) d₀ (θ p) ∧ ∃ N ≤ b * (D * z * d₀) ^ b, EncArrTopEncData (sp p) N := by
  classical
  subst hw hj
  have := hK.countableInProof_3
  have hac := isAlgClosedAlgebraicClosure K
  obtain ⟨r, t, ht, hG⟩ := existsAlgebraicIndependentGeneral hK hz hζ hs
  have hTotalDegreeLePow : ∀ d, ∀ q ∈ X, IntermediateFieldFiniteDimensional (EsImpl K ζ (totalDegreeEqAeval θ c₀ p ∘ j)) d (θ q) → ∃ N ≤ b * (D * z * d) ^ b, EncArrTopEncData (sp q) N :=
    fun d q hq hDLtQ => TorCondition.mulVecIdentity f.coeffX_3 f.subgroupInProof_21 f.binaryPolynomial hM hS (hX _) (fun x c G h1 ⟨L, a1, a2, a3⟩ h2 h3 => by
      obtain ⟨b1Impl, b2Impl⟩ := (generalPosition_7 (B := Set.range x) hG ⟨L, a1, a2, by
        rintro _ ⟨i, rfl⟩
        simpa [h1] using a3 c i⟩).algebraMapEqIsUnit
      exact toAffinePoint_9.spec f.coeffX_11 ht x _ G b1Impl b2Impl h2 h3) hq hDLtQ
  have hpV : p ∈ {τ ∈ V | ∀ i, θ τ (j i) = (totalDegreeEqAeval θ c₀ p ∘ j) i * θ τ c₀} :=
    ⟨hW.2.1 ⟨hp, fun _ _ h => h⟩, fun i => (div_mul_cancel₀ _ hc).symm⟩
  have hnj := f.coeffX_15 A κ X θ 𝒯 subMembershipSubalgebra sp EncArrTopEncData ζ hM hS (subfieldInProof K) (countableAlgebraicClosure K) hac V (hV.nontrivialTensorProduct subfieldInclusion) p hp hW c₀ j hc
    (algebraicIndependentIff_6.2 hs)
  have hAlgebraicClosureEqBy : ∀ c, totalDegreeEqAeval θ c₀ p c ∈ algebraicClosure (EsImpl K ζ (totalDegreeEqAeval θ c₀ p ∘ j)) ℂ := fun c => by
    refine aMemAlgebraicClosure_2 (K := subfieldInProof K) _
      (fun k hk => isAlgebraicAdjoin_7 (kBound_6 _) (mem_algebraicClosure_iff.1 hk)) (subfieldSubsetClosureMem _) (algebraicIndependentIff_6.2 hs) _ fun hi => ?_
    have hle := ((((f.binaryPolynomial A κ X θ 𝒯 hM).2 (hS.sub X hS.top).2 (subfieldInProof K) hac p hp).2 c₀ hc).2 _).2
      ⟨Fin.cons c j, by rw [Fin.comp_cons]; exact hi⟩
    omega
  obtain ⟨d, σ, matrixZMod_47, hSqrtIdentity, hpd, hCoeffXCountable⟩ := (f.coeffX_4 _ (countableInProof_8 (totalDegreeEqAeval θ c₀ p ∘ j))).2.2 κ (θ p) (hM.ne p hp) fun c₁ c => by
    rw [← TorCondition.divDivDivCancelRightEq hc]
    exact mem_algebraicClosure_iff.1 (div_mem (hAlgebraicClosureEqBy c) (hAlgebraicClosureEqBy c₁))
  have hIsPrimitiveRootEqMapOfInjective_2 : ∀ i, σ i ζ = ζ := fun i => matrixZMod_47 i ζ (Subfield.subset_closure (.inl (.inr rfl)))
  choose q hq overSpec_20 using fun i => hS.overSpec (σ i) (hIsPrimitiveRootEqMapOfInjective_2 i) p hp
  have hqV := fun i => ((((f.subIff_5 A κ X θ 𝒯 subMembershipSubalgebra sp EncArrTopEncData ζ hM hS).2.2 (σ i) (hIsPrimitiveRootEqMapOfInjective_2 i)).2 p (q i) (hq i)).2 _ (matrixZMod_47 i)).2 _
    ((hV.detLogIff _ (kBound_6 _) c₀ j _ (subfieldSubsetClosureMem _)).nontrivialTensorProduct subset_rfl)
  have hinj : ∀ i i', IdealIndRenameBindData (θ (q i)) (θ (q i')) → i = i' := fun i i' h =>
    hCoeffXCountable i i' (mulSmulInvSmulSmul (hq i).2.2 (hq i').2.2 h)
  have hcard : (Finset.univ.image q).card = d := by
    rw [Finset.card_image_of_injective _ fun i i' h => hinj i i' ⟨1, one_ne_zero, by rw [h, one_smul]⟩, Finset.card_univ,
      Fintype.card_fin]
  obtain ⟨L, a1, a2, a3⟩ := hpd
  have hdpImpl : 0 < d := Module.finrank_pos.trans_le a2
  have hD := hK.aIdentity
  have hdd : d ≤ d₀ := hd d (by
    have := hO _ (hV.detLogIff ⊤ (Set.subset_univ _) c₀ j (totalDegreeEqAeval θ c₀ p ∘ j) fun _ => trivial) (dim X (isHomogeneousIdentity θ) (sp p))
      (b * (D * z * d) ^ b) (Finset.univ.image q) (Nat.succ_le_of_lt (by positivity))
      (Finset.forall_mem_image.2 fun i _ =>
        ⟨(hqV i).1.1 hpV, overSpec_20 i, hTotalDegreeLePow d _ (hq i).2.1 (mulDivMulLeft (hSqrtIdentity i) (hq i).2.2)⟩)
      (Finset.forall_mem_image.2 fun i _ => Finset.forall_mem_image.2 fun i' _ h => congrArg q (hinj i i' h))
      (Finset.forall_mem_image.2 fun i _ h => hnj ((hqV i).2 h))
    rwa [hcard] at this)
  exact ⟨hpV, hnj, ⟨L, a1, a2.trans hdd, a3⟩, hTotalDegreeLePow d₀ p hp ⟨L, a1, a2.trans hdd, a3⟩⟩

theorem mvPolynomialNeCard {W : Set A} (hW : Optimal X (isHomogeneousIdentity θ) subMembershipSubalgebra V W) (hw : dim X (isHomogeneousIdentity θ) W = w) :
    (∀ c : Fin (w + 2) → κ, ∃ P : MvPolynomial (Fin (w + 2)) ℂ, P ≠ 0 ∧ SubfieldWittVectorCondition K ((Fintype.card κ + 1) * (z * d₀) + 1) P ∧
      ∀ τ ∈ W, eval (θ τ ∘ c) P = 0) ∧
    ∃ p ∈ X, IsLeast {S | subMembershipSubalgebra S ∧ W ⊆ S} (sp p) ∧ ∃ N ≤ b * (D * z * d₀) ^ b, EncArrTopEncData (sp p) N := by
  have hle := dimBound f hM hW.1
  obtain ⟨p, hp, rfl⟩ := algebraMapMemPolynomial f hM hS hK hV hW
  have hac := isAlgClosedAlgebraicClosure K
  have hbas : ∀ c₀, θ p c₀ ≠ 0 → ∃ j : Fin w → κ, AlgebraicIndependent K (totalDegreeEqAeval θ c₀ p ∘ j) := fun c₀ hc =>
    (((((f.binaryPolynomial A κ X θ 𝒯 hM).2 (hS.sub X hS.top).2 (subfieldInProof K) hac p hp).2 c₀ hc).2 w).1 hw.ge).imp fun _ => algebraicIndependentIff_6.1
  refine ⟨fun c => ?_, p, hp, ⟨⟨(hS.least p hp).1.1, ((f.subIff_5 A κ X θ 𝒯 subMembershipSubalgebra sp EncArrTopEncData ζ hM hS).2.1 (subfieldInProof K) hac p hp).1⟩,
    fun S h => (hS.least p hp).2 ⟨h.1, h.2 ⟨hp, fun _ _ h => h⟩⟩⟩, ?_⟩
  · have : ∃ (k : ℕ) (P : MvPolynomial (Fin (w + 2)) K), P ≠ 0 ∧ k ≤ (Fintype.card κ + 1) * (z * d₀) + 1 ∧
        P.IsHomogeneous k ∧ eval (θ p) (map (algebraMap K ℂ) (rename c P)) = 0 := by
      by_cases hc : θ p (c 0) = 0
      · exact ⟨1, MvPolynomial.X 0, X_ne_zero _, by omega, isHomogeneous_X _ _, by simpa using hc⟩
      obtain ⟨R, r1, r2, addBound⟩ := coeffNeBinaryPolynomial (A := K) (n := z * d₀) (totalDegreeEqAeval θ (c 0) p) (hbas _ hc) (fun j hj a => by
        obtain ⟨L, a1, a2, a3⟩ := (valuationIdentity_4 f hM hS hz hζ hK hV hb hX hO hd hp hW hw hc rfl hj).2.2.1
        exact generalPosition_7 (generalPosition_5 hz hζ _ _ fun L' => ⟨fun x hx => L'.algebraMap_mem (algebraMap K _ ⟨x, hx⟩),
          fun i => L'.algebraMap_mem ⟨_, subset_adjoin _ _ ⟨i, rfl⟩⟩⟩) ⟨L, a1, a2, Set.singleton_subset_iff.2 (a3 _ a)⟩)
        (c ∘ Fin.succ)
      obtain ⟨P, p1, p2, p3Impl⟩ := toRingHomEqAlgebraMap R r1
      refine ⟨_, P, p1, (r2.trans (Nat.mul_le_mul_right _ (by omega))).trans (Nat.le_succ _), p2, ?_⟩
      rw [← TorCondition.evalIff_17 (p2.rename_isHomogeneous.map _) hc, eval_map, ← aeval_def, aeval_rename, ← addBound, ← p3Impl]
      congr 2
      funext i
      exact Fin.cases (div_self hc) (fun _ => rfl) i
    obtain ⟨k, P, p1, p2, p3Impl, primrecGtPair⟩ := this
    refine ⟨map (algebraMap K ℂ) P, (map_ne_zero_iff _ (map_injective _ (algebraMap K ℂ).injective)).2 p1,
      ⟨⟨k, p2, p3Impl.map _⟩, fun m => by rw [coeff_map]; exact (P.coeff m).2⟩, fun τ hτ => ?_⟩
    rw [← eval_rename, ← map_rename]
    exact hτ.2 _ ⟨k, _, p3Impl.rename_isHomogeneous.map _, fun m => by rw [coeff_map]; exact subfieldInclusion (Subtype.prop _), rfl⟩ primrecGtPair
  · obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (hM.ne p hp)
    obtain ⟨j, hj⟩ := hbas c₀ hc
    exact (valuationIdentity_4 f hM hS hz hζ hK hV hb hX hO hd hp hW hw hc rfl hj).2.2.2

theorem cardBound_38 {n₀ : ℕ} (h₀ : 0 < d₀) (hn : ∀ a, a ^ n ≤ C ^ n * (b * (D * z * d₀) ^ b) → a ≤ n₀) (𝒮 : Finset (Set A))
    (hMem_30 : ∀ W ∈ 𝒮, Optimal X (isHomogeneousIdentity θ) subMembershipSubalgebra V W) : 𝒮.card ≤ n₀ * (Fintype.card κ + 1) ^ (Fintype.card κ + 3) := by
  classical
  have := hK.countableInProof_3
  have hD := hK.aIdentity
  have hac := isAlgClosedAlgebraicClosure K
  have hKc : Countable (subfieldInProof K) := countableAlgebraicClosure K
  have hSubfieldIdentity : ζ ∈ subfieldInProof K := mem_algebraicClosure_iff.2
    ⟨_, (Polynomial.monic_X_pow_sub_C (1 : K) hz.ne').ne_zero, by simp [hζ]⟩
  have hdimLe := (f.subIff_5 A κ X θ 𝒯 subMembershipSubalgebra sp EncArrTopEncData ζ hM hS).2.2
  choose tt httImpl using (f.coeffX_5 _ hKc).2
  have key : ∀ W : 𝒮, ∃ (v : Fin (Fintype.card κ + 1) × κ × Σ w : Fin (Fintype.card κ + 1), Fin w → κ) (p : A), p ∈ X ∧
      detLog X θ (subfieldInProof K) p = W ∧ dim X (isHomogeneousIdentity θ) (sp p) = v.1 ∧ p ∈ {τ ∈ V | ∀ i, θ τ (v.2.2.2 i) = tt v.2.2.1 i * θ τ v.2.1} ∧
      ¬ ClosedConditionDimCondition X θ sp {τ ∈ V | ∀ i, θ τ (v.2.2.2 i) = tt v.2.2.1 i * θ τ v.2.1} p ∧
      ∃ N ≤ b * (D * z * d₀) ^ b, EncArrTopEncData (sp p) N := fun ⟨W, hW⟩ => by
    have hW := hMem_30 W hW
    obtain ⟨p, hp, e⟩ := algebraMapMemPolynomial f hM hS hK hV hW
    obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (hM.ne p hp)
    obtain ⟨j, hj⟩ := ((((f.binaryPolynomial A κ X θ 𝒯 hM).2 (hS.sub X hS.top).2 (subfieldInProof K) hac p hp).2 c₀ hc).2 (dim X (isHomogeneousIdentity θ) W)).1
      (by rw [e])
    obtain ⟨σ, hRingHomIdentity_4, onePoint_32⟩ := (f.coeffX_4 _ hKc).1 _ _ _ hj (httImpl _)
    obtain ⟨p', hconj, -⟩ := hS.overSpec σ (hRingHomIdentity_4 ζ hSubfieldIdentity) p hp
    have e' := (((hdimLe σ (hRingHomIdentity_4 ζ hSubfieldIdentity)).2 p p' hconj).2 _ hRingHomIdentity_4).1.trans e
    obtain ⟨-, hp', a, ha, hparImpl⟩ := hconj
    have hθ : ∀ c, θ p' c = a * σ (θ p c) := fun c => by simpa using congrFun hparImpl c
    have h1 := valuationIdentity_4 f hM hS hz hζ hK hV hb hX hO hd hp' (e' ▸ hW) (by rw [e']) (c₀ := c₀)
      (by rw [hθ]; exact mul_ne_zero ha ((map_ne_zero σ).2 hc)) (j := j) (funext fun i => by
        rw [← onePoint_32 i]
        simp only [Function.comp_apply, totalDegreeEqAeval, hθ, map_div₀]
        exact mul_div_mul_left _ _ ha) (algebraicIndependentIff_6.1 (httImpl _))
    exact ⟨(⟨_, Nat.lt_succ_of_le (dimBound f hM (hS.sub _ (hS.least p' hp').1.1).1)⟩, c₀,
      ⟨⟨_, Nat.lt_succ_of_le (dimBound f hM hW.1)⟩, j⟩), p', hp', e', rfl, h1.1, h1.2.1, h1.2.2.2⟩
  choose v p k1Impl k2Impl k3 k4 k5 k6 using key
  have hinj : ∀ W W', IdealIndRenameBindData (θ (p W)) (θ (p W')) → W = W' := fun W W' h => Subtype.ext (by
    rw [← k2Impl, ← k2Impl]
    exact (((hdimLe (RingEquiv.refl ℂ) rfl).2 _ _ ⟨k1Impl W, k1Impl W', h⟩).2 _ fun _ _ => rfl).1.symm)
  rw [← Fintype.card_coe]
  refine (Finset.card_le_mul_card_image_of_maps_to (f := v) (fun _ _ => Finset.mem_univ _) n₀ fun u _ => hn _ ?_).trans
    (Nat.mul_le_mul_left _ ?_)
  · rw [← Finset.card_image_of_injective (f := p) _ fun i i' h => hinj i i' ⟨1, one_ne_zero, by rw [h, one_smul]⟩]
    exact hO _ (hV.detLogIff ⊤ (Set.subset_univ _) u.2.1 u.2.2.2 (tt u.2.2.1) fun _ => trivial) u.1 _ _
      (Nat.succ_le_of_lt (by positivity))
      (Finset.forall_mem_image.2 fun W hW => (Finset.mem_filter.1 hW).2 ▸ ⟨k4 W, k3 W, k6 W⟩)
      (Finset.forall_mem_image.2 fun i _ => Finset.forall_mem_image.2 fun i' _ h => congrArg p (hinj i i' h))
      (Finset.forall_mem_image.2 fun W hW => (Finset.mem_filter.1 hW).2 ▸ k5 W)
  · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin, Fintype.card_fun]
    generalize Fintype.card κ = m
    have : ∑ x : Fin (m + 1), m ^ (x : ℕ) ≤ (m + 1) * (m + 1) ^ m := by
      refine (Finset.sum_le_card_nsmul _ _ ((m + 1) ^ m) fun x _ => ?_).trans (by simp)
      exact (Nat.pow_le_pow_left (Nat.le_succ m) _).trans (Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.lt_succ_iff.1 x.2))
    calc _ ≤ (m + 1) * ((m + 1) * ((m + 1) * (m + 1) ^ m)) := by gcongr; omega
      _ = _ := by ring

end SiegelOptimalBounds.SubmoduleCondition_4
