import P.MixedShimuraVarieties.LieAlgebraLifts.CardBound
import P.MixedShimuraVarieties.JacobiForms.CastAddToC
import P.MixedShimuraVarieties.MixedShimuraBounds.SubmoduleCompletionCondition

set_option autoImplicit false
noncomputable section
namespace MixedShimura.T
open Matrix PureShimura PureShimura.L PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition PureShimura.AdelicGaloisAction.arithmeticActionSubring SubmoduleFinAttributeCandData MixedShimuraBounds MixedShimuraBounds.MaxSizeSynthInstanceTheory
open PureShimuraBounds (ContainsSpecialLinearImpl A submoduleCompletion IsAlgebraicSubringCondition mvPowerSeries_3 subalgebraInProof_3 submoduleInProof_31)
open PureShimuraBounds.AckLeAckLtAckRightTheory (subringMono subringInProof_14 subringCard)
open PureShimuraBounds.K (cardGt sAImpl containsSpecialLinearIntermediate)
open SiegelModularVarieties (matrixSymplecticGroup)
open OptimalSubvarieties (boundedDegreeMembership)
variable {g r Z Y : ℕ} {F : ℕ → ℕ}

theorem castLeMatrix {D : Dt} (h : mvPowerSeries_3 D Z) (l : Z ≤ Y) : mvPowerSeries_3 D Y :=
  ⟨le_trans h.1 l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Nat.cast_le.2 l)⟩, fun i => subringMono (h.2.2 i) l⟩
theorem matrixInProof_221 {B : SubmoduleFinAttributeCandData g} (h : genSubgroupEquiv B Z) (l : Z ≤ Y) : genSubgroupEquiv B Y :=
  ⟨castLeMatrix h.1 l, castLeMatrix h.2.1 l, castLeMatrix h.2.2.1 l, fun i j k => subringMono (h.2.2.2 i j k) l⟩
theorem elimBoundIff_4 {n n' m : ℕ} {e : Fin n ⊕ Fin n' ≃ Fin m} {α : Type} {x x'} (Q : α → Prop) :
    (∀ i, Q (elimBound_2 e x x' i)) ↔ (∀ i, Q (x i)) ∧ ∀ i, Q (x' i) := e.surjective.forall.trans (Sum.forall.trans (by simp [elimBoundEqElim]))
theorem rangeInclusionEqSum_2 {n : ℕ} (b : Fin n → matrixSymplecticGroup g ℤ) (a : MatrixMvPolynomialCondition n ℂ) (p q) : rangeInclusion ℂ b a p q = ∑ i, a i * b i p q := by
  simp [rangeInclusionCast, Matrix.sum_apply]
theorem castHomCastIntCast {B : SubmoduleFinAttributeCandData g} {b} (e : B.ρ = rangeInclusion ℚ b) (h : genSubgroupEquiv B Z) (i p q) : IsAlgebraicSubringCondition Z (b i p q : ℂ) := by
  have := PureShimuraBounds.K.P.algebraMapIff_2 (Rat.castHom ℂ) (h.2.2.2 i p q)
  rw [e, rangeInclusionEqDerivation] at this
  exact Rat.cast_intCast (α := ℂ) (b i p q) ▸ this
theorem continuousLinearMapProj {D E : Dt} (ε : Fin D.n → Fin E.n) (z : ContainsSpecialLinearImpl Z) (h : ∀ y ∈ E.X, (fun a => y (ε a)) ∈ D.X)
    (colIdentity : ∀ x y : MatrixMvPolynomialCondition E.n ℚ, (fun a => (ad E.L ℚ x *ᵥ y) (ε a)) = ad D.L ℚ (fun a => x (ε a)) *ᵥ fun a => y (ε a)) :
    ∃ α, subalgebraInProof_3 Z α ∧ submoduleInProof_31 E D α 0 ∧ ∀ y, matrixInProof_4 α *ᵥ y + 0 = fun a => y (ε a) := by
  obtain ⟨α, e⟩ : ∃ α : Matrix (Fin D.n) (Fin E.n) ℚ, ∀ a k, α a k = if ε a = k then 1 else 0 := ⟨of fun a k => _, fun _ _ => rfl⟩
  have k : ∀ y, α *ᵥ y = fun a => y (ε a) := fun y => funext fun a => by simp [e, mulVec, dotProduct]
  have k' : ∀ y, matrixInProof_4 α *ᵥ y + 0 = fun a => y (ε a) := fun y => funext fun a => by
    simp [e, matrixInProof_4, mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ)]
  have o : 1 ≤ Z := le_trans (by decide) z
  refine ⟨α, fun a j => ?_, ⟨fun x => ext_iff_mulVec.2 fun y => ?_, ⟨by simp [ad], ?_⟩, fun y u => k' y ▸ h y u⟩, k'⟩
  · rw [e]
    split_ifs
    exacts [Int.cast_one (R := ℚ) ▸ subringInProof_14 (by simpa using o) o, subringCard o]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, k, k, k, colIdentity]
  · refine Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => ?_
    rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨(TorCondition.submoduleMemBot (mem_connectedComponentIn D.mem)).2.1, zero_mem _⟩ : D.subDep 0 ≤ ⊥) u), mulVec_zero]

variable {B B' : SubmoduleFinAttributeCandData g} {B₂ : SubmoduleFinAttributeCandData (g + g)} {E₂ : Dt} {e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n}
  {e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n} {b : Fin B.DsImpl.n → matrixSymplecticGroup g ℤ} {b' : Fin B'.DsImpl.n → matrixSymplecticGroup g ℤ} {b₂ : Fin B₂.DsImpl.n → matrixSymplecticGroup (g + g) ℤ}
  {Λ : Matrix (Fin B₂.E.n) (Fin E₂.n) ℤ}
theorem matrixInProof_25.small (h : matrixInProof_25 e e₂ b b' b₂ Λ) (ρ : B.ρ = rangeInclusion ℚ b) (ρ' : B'.ρ = rangeInclusion ℚ b') (ρ₂ : B₂.ρ = rangeInclusion ℚ b₂) (s : genSubgroupEquiv B Z) (s' : genSubgroupEquiv B' Z)
    (s₂ : genSubgroupEquiv B₂ Z) (i k) : |Λ i k| ≤ A 5 Z := by
  have z := s.1.1
  have o : 1 ≤ Z := le_trans (by decide) z
  have l := fun j => MixedShimuraBounds.monotoneIterateOfIdLeLtAckRightLe_2 (Nat.zero_le j) Z
  obtain ⟨a, d, a', d', w⟩ := gEqInl (e₂ := e₂) (Pi.single k (1 : ℂ))
  have q : ∀ j, IsAlgebraicSubringCondition Z (Pi.single (M := fun _ => ℂ) k 1 j) := fun j => by
    rw [Pi.single_apply]
    split_ifs
    exacts [Int.cast_one (R := ℂ) ▸ subringInProof_14 (by simpa using o) o, subringCard o]
  rw [w, elimBoundIff_4, elimBoundIff_4, elimBoundIff_4] at q
  obtain ⟨t, u, v⟩ := h.ex ℂ a d a' d'
  have : ∀ j, IsAlgebraicSubringCondition (A 5 Z) (elimBound_2 B₂.e t (elimBound_2 e d d') j) := (elimBoundIff_4 _).2 ⟨fun j => addIdentity_20 4 1 Z ▸ bindEqAdd ((sAImpl z).factorialBoundIdentity 1) (s₂.2.1.2.1.1.trans (l 1))
    (b := fun p : _ × _ => fun i => b₂ i p.1 p.2) (t := fun p => rangeInclusion ℂ b₂ t p.1 p.2) (fun p i => subringMono (castHomCastIntCast ρ₂ s₂ _ _ _) (l 1)) (fun p => by
      rw [v, reindexIdentity_3, reindex_apply, submatrix_apply]
      generalize (OptimalSubvarieties.e3Impl g g).symm p.1 = p1
      generalize (OptimalSubvarieties.e3Impl g g).symm p.2 = p2
      rcases p1 with p1 | p1 <;> rcases p2 with p2 | p2
      exacts [(rangeInclusionEqSum_2 b a p1 p2).symm.subst (inlIdentity_2 z s.2.1.2.1.1 q.1.1 fun i => castHomCastIntCast ρ s i _ _), subringCard (o.trans (l 1)),
        subringCard (o.trans (l 1)), (rangeInclusionEqSum_2 b' a' p1 p2).symm.subst (inlIdentity_2 z s'.2.1.2.1.1 q.2.1 fun i => castHomCastIntCast ρ' s' i _ _)])
    (fun x => ⟨fun c => h.m₂.injectiveRangeInclusion (Matrix.ext fun p p' => (rangeInclusionEqSum_2 _ _ _ _).trans (c (p, p'))), fun c p => c ▸ (rangeInclusionEqSum_2 _ _ _ _).symm⟩) j,
    (elimBoundIff_4 _).2 ⟨fun j => subringMono (q.1.2 j) (l 5), fun j => subringMono (q.2.2 j) (l 5)⟩⟩
  rw [← u, ← w] at this
  simpa using ((PureShimuraBounds.K.ForAllDataInProof.denIsIntegral _ _ (this i)).2.2.2.2.2.2 (Λ i k) (by simp)).2
theorem matrixInProof_25.existsCastMulVecLin (h : matrixInProof_25 e e₂ b b' b₂ Λ) (a₀ : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (smImpl : PureShimuraBounds.MatrixNatCastNatAbsTheory.ContainsSpecialLinearSubDepCondition) (grImpl : submoduleCompletion F) (fractionRingAlgebraMap : PureShimuraBounds.SubmoduleIsHomogeneousCondition F) (s₂ : mvPowerSeries_3 E₂ Z)
    (s : mvPowerSeries_3 B₂.E Z) (hA : ∀ i j, |Λ i j| ≤ A 5 Z) {U N y} (o : E₂.SubSubmoduleCondition U y) (d : E₂.MatrixSubmoduleCondition U N) (n : N ≤ Z) :
    ∃ N' ≤ F^[5] Z, B₂.E.MatrixSubmoduleCondition (U.map (Λ.map Int.cast).mulVecLin) N' := by
  obtain ⟨a, la, ha⟩ := smImpl B₂.E Z s.1 ⟨s.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (s.2.1.2 i j k))⟩
  obtain ⟨γ, hγ, q⟩ := (fractionRingAlgebraMap E₂ Z s₂).1 y o.1
  have t := (((x.lv E₂ 3).1 γ).1 hγ).1
  have o' := (TorCondition.algebraicIndependentEqZero x.lv x.mulVecLinArithmeticAction t o).1
  obtain ⟨v, hvImpl⟩ := ((x.addBound_3 E₂ _ _ o').2.1 N).1 (TorCondition.mulVecLinInProof t d)
  have sp : SubmoduleSpanCondition _ (F (F Z) * N ^ 2) := LeAddOneMapMonoTheory.idealBound hvImpl o' fun i => Submodule.subset_span ⟨(hvImpl.2 _).1, _, rfl, fun j => by
    rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
    exact_mod_cast (fractionRingAlgebraMap E₂ _ (castLeMatrix s₂ (rStrictBound grImpl Z).le)).2.1 _ _ N v q o' hvImpl j i⟩
  obtain ⟨N', nb, totalDegreeIffEval⟩ := (ha _ (E₂.n * (A 5 Z * (F (F Z) * N ^ 2))) (Submodule.map_le_iff_le_comap.2 (FiniteDimensionalMatrixCondition.adjoinEqTop sp fun w u v =>
    Submodule.subset_span ⟨⟨_, u, rfl⟩, Λ *ᵥ w, (TorCondition.castInProof _ _).symm, fun i => FiniteDimensionalMatrixCondition.valuationLePow (hA i) v⟩))).1 _
    (h.evalIdentity.inlEqMvPolynomial (fun w => by rw [matrixCast_4, h.colIdentity]) (h.castInProof_13 a₀.l o'.1) o')
  obtain ⟨η, i, j⟩ := h.subgroupEquiv_2 a₀.G.f.coefficientNormInProof_4 a₀.G.f.coeffX x.lv (inv_mem hγ)
  refine ⟨N', nb.trans ?_, ?_⟩
  · have l : Z ≤ F^[4] Z := powBoundInProof_28 grImpl (Nat.zero_le 4) Z
    have z : ContainsSpecialLinearImpl (F^[4] Z) := le_trans s.1 l
    have c := fun j (u : j ≤ 9 * 4) => (MixedShimuraBounds.monotoneIterateOfIdLeLtAckRightLe_2 u Z).trans (powBoundInProof_22 grImpl 4 Z)
    have : PureShimuraBounds.K.mulIdentity (cardGt z) E₂.n 0 := ⟨s₂.2.1.1.trans l⟩
    have : PureShimuraBounds.K.mulIdentity (cardGt z) N 0 := ⟨n.trans l⟩
    have : PureShimuraBounds.K.mulIdentity (cardGt z) a 0 := ⟨la.trans (c 30 (by omega))⟩
    have : PureShimuraBounds.K.mulIdentity (cardGt z) (A 5 Z) 0 := ⟨c 5 (by omega)⟩
    have : PureShimuraBounds.K.mulIdentity (cardGt z) (F (F Z)) 0 := ⟨powBoundInProof_28 grImpl (m := 2) (by omega) Z⟩
    exact (containsSpecialLinearIntermediate z _).trans (((MixedShimuraBounds.monotoneIterateOfIdLeLtAckRightLe_2 (by omega) _).trans (grImpl.le _)).trans (powBoundInProof_66 grImpl le_rfl))
  convert TorCondition.mulVecLinInProof i totalDegreeIffEval using 1
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  refine congrArg (Submodule.map · _) (LinearMap.ext fun w => ?_)
  simp only [LinearMap.comp_apply, mulVecLin_apply, j]
  rw [mulVec_mulVec w (algebraMapIffMul γ⁻¹), show algebraMapIffMul γ⁻¹ * algebraMapIffMul γ = 1 from (idealIdentityIdentity γ).2, one_mulVec]
theorem existsSingleIdentity (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (smImpl : PureShimuraBounds.MatrixNatCastNatAbsTheory.ContainsSpecialLinearSubDepCondition) (grImpl : submoduleCompletion F) (fractionRingAlgebraMap : PureShimuraBounds.SubmoduleIsHomogeneousCondition F) (p : SubgroupZModCondition_2 e) (p₂ : SubgroupZModCondition_2 e₂) (s : genSubgroupEquiv B Z) (s' : genSubgroupEquiv B' Z)
    (s₂ : genSubgroupEquiv B₂ Z) (t : mvPowerSeries_3 E₂ Z) (G : CoeffConstantZeroCondition E₂.n) : ∃ U : CoeffConstantZeroCondition B₂.E.n, (∀ N ≤ Z, ∀ y, E₂.SubSubmoduleCondition G y → E₂.MatrixSubmoduleCondition G N → ∃ N' ≤ F^[5] Z, B₂.E.MatrixSubmoduleCondition U N') ∧
      ∀ 𝔥 (x : B.P r) (x' : B'.P r), IntegralIdentityLogCondition (B := B₂) (𝔥, U) (boundedDegreeMembership x.1 x'.1, degreeOfEqMinpoly e x.2 x'.2) ↔ KeepKeepData B B' e₂ 𝔥 G x x' := by
  obtain ⟨b, ρ, m⟩ := rangeInclusionIdentity B.singleIdentity_6
  obtain ⟨b', ρ', m'⟩ := rangeInclusionIdentity B'.singleIdentity_6
  obtain ⟨b₂, ρ₂, m₂⟩ := rangeInclusionIdentity B₂.singleIdentity_6
  obtain ⟨Λ, h⟩ := existsMatrix_8 p p₂ m m' m₂
  refine ⟨_, fun N n y o d => h.existsCastMulVecLin a x smImpl grImpl fractionRingAlgebraMap t s₂.2.2.1 (h.small ρ ρ' ρ₂ s s' s₂) o d n, fun 𝔥 z z' => and_congr_right fun u => ?_⟩
  obtain ⟨m1, prodEqMul⟩ := (OptimalSubvarieties.LT.ReindexApplyFromBlocksTheory.addIff_5 _ _).1 u.1
  refine and_congr ((filterMembership B₂ u.1).trans ((p.2.1 _ _).trans ((p₂.2.1 _ _).trans (and_congr (filterMembership B m1) (filterMembership B' prodEqMul))).symm))
    (and_congr h.evalIdentity.intermediateFieldGt ?_)
  rw [h.filterInProof_4 a.l m1 prodEqMul, ← matrixCast_4]
  exact h.evalIdentity.zModIff

end MixedShimura.T
