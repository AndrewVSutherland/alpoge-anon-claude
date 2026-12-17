import P.InvariantKernelsAndNorms.RootOfUnityAverages.PosSemidefPosDef
import P.PureShimuraVarieties.SiegelSets.UpMax
import P.PureShimuraBounds.ModelsAndOptimalHeights.ValuationLtOne
import P.InvariantKernelsAndNorms.RootOfUnityAverages.StarMatrixMulVec
import P.PureShimuraVarieties.SymplecticEmbeddings.MatrixMulApplyCondition

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.submoduleInProof_47.CommuteDiagonalDiagonalMapTheory
open PureShimura Matrix NormedSpace Filter Topology PureShimura.L PureShimura.FixedLocusForms PureShimura.FixedLocusForms.TraceFormEmbeddings PureShimura.FixedLocusForms.CentralizerPairTheory PureShimura.InvariantKernel.A PureShimuraBounds.K
open W (matrixInProof_6 subgroupInProof_4)
open InvariantKernel (instValuationSubringMax CardSubMembershipCondition)
variable {D : Dt} {m n : ℕ} {Q g g' u : FlipCondition D.n ℝ} {y : MatrixMvPolynomialCondition D.n ℝ}

def matrixInProof_2 (Q g g' : FlipCondition n ℝ) : Prop := ∀ (μ : ℝ) (w : MatrixMvPolynomialCondition n ℝ), gᵀ * Q = Q * g' ∧ g * g' = g' * g ∧ ((g + g') *ᵥ w = μ • w → ¬ w = 0 → 0 < μ)
theorem finrankEqProd (h : y ∈ D.X) (a : N.IsUnitCondition D g) (k : matrixInProof_2 (D.summableGtExp y) g g') : g ∈ subgroupInProof_4 D := by
  obtain ⟨n1, d⟩ := ArithmeticBoundConditionCondition.subEqSubmoduleSystem (ArithmeticBoundConditionCondition.matrixPosDef_2 (yMemPts h)) (c := ArithmeticBoundConditionCondition.ofRealIdentity g) (c' := ArithmeticBoundConditionCondition.ofRealIdentity g') (by
    rw [ArithmeticBoundConditionCondition.matrixConjOfRealEq, ← map_mul, ← map_mul]; exact congrArg _ (k 0 0).1) (by rw [← map_mul, (k 0 0).2.1, map_mul])
  have re : ∀ a ∈ ArithmeticBoundConditionCondition.subringInProof_10 (ArithmeticBoundConditionCondition.ofRealIdentity g), 0 < a.re := fun a ⟨v, v0, e⟩ => by
    have e' : ArithmeticBoundConditionCondition.ofRealIdentity (g + g') *ᵥ v = ((2 * a.re : ℝ) : ℂ) • v := by rw [map_add, add_mulVec, e, n1 a v e, ← add_smul, ← Complex.add_conj]; rfl
    refine pos_of_mul_pos_right (a := 2) (by_contra fun c => v0 (funext fun i => Complex.ext
      (congrFun (not_not.1 (mt ((k _ fun j => (v j).re).2.2 (funext fun j => ?_)) c)) i)
      (congrFun (not_not.1 (mt ((k _ fun j => (v j).im).2.2 (funext fun j => ?_)) c)) i))) zero_le_two
    · simpa [mulVec, dotProduct] using congrArg Complex.re (congrFun e' j)
    · simpa [mulVec, dotProduct] using congrArg Complex.im (congrFun e' j)
  have z : ∀ a ∈ ArithmeticBoundConditionCondition.subringInProof_10 (ArithmeticBoundConditionCondition.ofRealIdentity g), a ≠ 0 := fun a h e => (re a h).ne' (congrArg _ e)
  have ar := fun a h => abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (.inl (re a h)))
  obtain ⟨Z, a1, a2⟩ := ArithmeticBoundConditionCondition.aevalEqPolynomial (yMemPts h) (ArithmeticBoundConditionCondition.ofRealHomInProof a.2) d (ψ := Complex.log) (fun a ha b hb => (Complex.log_mul_eq_add_log_iff (z a ha) (z b hb)).2
    ⟨by linarith [(ar a ha).1, (ar b hb).1], by linarith [(ar a ha).2, (ar b hb).2]⟩) (g := 1) (fun x => by simp) (mul_one _) fun a h =>
    ⟨star a, Complex.log_conj a (by linarith [(ar a h).2, Real.pi_pos]), fun v e => by
      rw [map_one, one_mulVec, ← star_smul, ← e, ArithmeticBoundConditionCondition.starEqStarRingEnd_2, ArithmeticBoundConditionCondition.starRingEndIdentity_14]⟩
  rw [map_one, one_mulVec] at a1
  obtain ⟨Z, rfl⟩ := ArithmeticBoundConditionCondition.isNonarchimedeanIff a1
  exact ArithmeticBoundConditionCondition.injectiveInProof_51 (d.ext fun a ha v e => by rw [ArithmeticBoundConditionCondition.expIdentity_102, a2 a v e, Complex.exp_log (z a ha), e] : ArithmeticBoundConditionCondition.ofRealIdentity g = ArithmeticBoundConditionCondition.ofRealIdentity (exp (ad D.L ℝ Z))) ▸ expMemSubgroup Z
theorem mulEqDiagonal_2 {S g g' : FlipCondition n ℝ} (p : S.PosDef) {μ : ℝ} {w} (a : ¬ w = 0 → 0 < w ⬝ᵥ S *ᵥ g *ᵥ w ∧ 0 < w ⬝ᵥ S *ᵥ g' *ᵥ w) (e : (g + g') *ᵥ w = μ • w)
    (z : ¬ w = 0) : 0 < μ := by
  have := add_pos (a z).1 (a z).2
  rw [← dotProduct_add, ← mulVec_add, ← add_mulVec, e, mulVec_smul, dotProduct_smul] at this
  exact pos_of_mul_pos_left this (p.dotProduct_mulVec_pos z).le
theorem equivPerm {S : FlipCondition n ℝ} (p : S.PosDef) (v w : MatrixMvPolynomialCondition n ℝ) : v ⬝ᵥ S *ᵥ w = w ⬝ᵥ S *ᵥ v := by
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, show Sᵀ = S from p.1]
theorem subgroupFgIff : SubgroupRingAutCondition := fun D y g g' h a b c k => finrankEqProd h a fun _ w => ⟨b, c, mulEqDiagonal_2 (TorCondition.posDefInProof h) fun z => ⟨k w z, by
  rw [mulVec_mulVec, ← b, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, equivPerm (TorCondition.posDefInProof h)]; exact k w z⟩⟩
variable (D Q u) in
def MatrixSubgroupCondition_2 : Prop := ∃ a b b' : FlipCondition D.n ℝ, N.IsUnitCondition D a ∧ N.IsUnitCondition D b ∧ matrixInProof_2 Q a a ∧ matrixInProof_2 Q b b' ∧ u = a * b
theorem existsIsRelPrimePderiv (h : y ∈ D.X) (m : u ∈ subgroupInProof_4 D) (k : (D.summableGtExp y * u + (D.summableGtExp y * u)ᵀ).PosDef) : MatrixSubgroupCondition_2 D (D.summableGtExp y) u := by
  have p := TorCondition.posDefInProof h
  have k' : ∀ w, ¬ w = 0 → 0 < w ⬝ᵥ D.summableGtExp y *ᵥ u *ᵥ w := fun w z => by
    have := k.dotProduct_mulVec_pos z
    rw [star_trivial, add_mulVec, dotProduct_add, mulVec_transpose, dotProduct_comm w (_ ᵥ* _), ← dotProduct_mulVec, ← mulVec_mulVec] at this
    linarith
  obtain ⟨v, idealSpan, e, -⟩ := vIdentity_3 h ((connectedComponentInSubsetIsClosed m).2 y h)
  have q : (D.summableGtExp y * exp (ad D.L ℝ v)).PosDef := by
    have := (PpImpl.ex (yMemPts h) (Y := -v) ((mulVec_neg _ _).trans (congrArg _ idealSpan))).2.2.1
    rwa [matrixMapNegEq, neg_neg] at this
  have measureInProof_2 := expMemSubgroup (D := D) v
  generalize exp (ad D.L ℝ v) = a at e q measureInProof_2
  obtain ⟨b, submoduleInProof_8, rfl⟩ : ∃ b ∈ subgroupInProof_4 D, u = a * b := ⟨_, mulMemSubgroup (subgroupMembership measureInProof_2) m, by rw [← mul_assoc, (cardEqA measureInProof_2).1, one_mul]⟩
  have f := AutomorphicForms.P.matrixIdentity_77 (connectedComponentInSubsetIsClosed submoduleInProof_8).1 y
  rw [mulVec_injective_of_isUnit (.of_mul_eq_one _ (cardEqA measureInProof_2).1) ((mulVec_mulVec y a b).trans e)] at f
  refine ⟨a, b, b⁻¹, (connectedComponentInSubsetIsClosed measureInProof_2).1, (connectedComponentInSubsetIsClosed submoduleInProof_8).1, fun _ w => ⟨(congrArg (aᵀ * ·) p.1.symm).trans ((transpose_mul _ a).symm.trans q.1), rfl,
    mulEqDiagonal_2 p fun z => and_self_iff.2 (mulVec_mulVec w _ a ▸ q.dotProduct_mulVec_pos z)⟩, fun _ w => ⟨(congrArg (bᵀ * ·) f).trans (by
      rw [← mul_assoc, ← transpose_mul, (cardEqA submoduleInProof_8).2, transpose_one, one_mul]), (cardEqA submoduleInProof_8).1.trans (cardEqA submoduleInProof_8).2.symm, mulEqDiagonal_2 q fun z => ⟨?_, ?_⟩⟩, rfl⟩
  · simpa only [← mulVec_mulVec] using k' w z
  have := k' (b⁻¹ *ᵥ w) fun c => z (by rw [← one_mulVec w, ← (cardEqA submoduleInProof_8).1, ← mulVec_mulVec, c, mulVec_zero])
  rwa [mulVec_mulVec w, mul_assoc, (cardEqA submoduleInProof_8).1, mul_one, mulVec_mulVec, equivPerm q] at this
theorem mulIdentity_896 (A : FlipCondition m ℝ) : ∀ᶠ B in 𝓝 A, ∃ P Q, A = P * B * Q := by
  obtain ⟨r, e⟩ := (toLin' A).rangeRestrict.exists_rightInverse_of_surjective (toLin' A).range_rangeRestrict
  obtain ⟨b, rfl⟩ := r.exists_extend
  obtain ⟨b, rfl⟩ := toLin'.surjective b
  have i : A * (b * A) = A := ext_iff_mulVec.2 fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]; exact congrArg Subtype.val (LinearMap.congr_fun e ⟨_, v, rfl⟩)
  refine (((show Continuous fun B : FlipCondition m ℝ => 1 + b * (B - A) by fun_prop).matrix_det.tendsto' A 1 (by simp)).eventually_ne one_ne_zero).mono
    fun B h => ⟨A * (1 + b * (B - A))⁻¹ * b, b * A, ?_⟩
  rw [mul_assoc, mul_assoc, show b * (B * (b * A)) = (1 + b * (B - A)) * (b * A) by
    rw [add_mul, one_mul, mul_assoc, sub_mul, i, mul_sub, add_sub_cancel], mul_assoc, nonsing_inv_mul_cancel_left _ _ h.isUnit, i]
section
variable (r : Fin n → FlipCondition m ℝ) (ψ a : FlipCondition m ℝ) (t : FlipCondition n ℝ)
def Zd (Y : FlipCondition m ℝ) : Prop := ∀ x : MatrixMvPolynomialCondition n ℝ, Y * a = a * Y ∧ (t *ᵥ x = x → Y * ∑ k, x k • r k = (∑ k, x k • r k) * Y)
def Ci (E : FlipCondition m ℝ) : Prop := ∀ Y : FlipCondition m ℝ, E * E = E ∧ Zd r a t E ∧ (Zd r a t Y → E * Y = Y * E)
def KInProof (h : FlipCondition n ℝ) (A : FlipCondition m ℝ) : Prop := ∀ x : MatrixMvPolynomialCondition n ℝ, Aᵀ * ψ * A = ψ ∧ A * a = a * A ∧ A * ∑ k, x k • r k = (∑ k, (h *ᵥ x) k • r k) * A
end
variable (D Q) in
def polynomialMvPolynomial_6 (r : Fin D.n → FlipCondition m ℝ) (ψ a : FlipCondition m ℝ) (t : Fin 2 → FlipCondition D.n ℝ) (c : ℝ) : Prop := ∀ l : Fin 2 → FlipCondition D.n ℝ,
  (∀ i, N.IsUnitCondition D (l i) ∧ l i * l i = 1 ∧ ∀ w : MatrixMvPolynomialCondition D.n ℝ, c * ((l i - t i) *ᵥ w) ⬝ᵥ Q *ᵥ (l i - t i) *ᵥ w ≤ w ⬝ᵥ Q *ᵥ w) →
    ∃ (u : Fin 2 → FlipCondition D.n ℝ) (U : Fin 2 → FlipCondition m ℝ) (V : FlipCondition m ℝ), (∀ i, MatrixSubgroupCondition_2 D Q (u i) ∧ KInProof r ψ a (u i) (U i) ∧ l i * u i = u i * t i) ∧
      V * U 1 = 1 ∧ ∀ N E : FlipCondition m ℝ, Ci r a (t 0) N → Ci r a (t 1) E → ∃ P P' : FlipCondition m ℝ, E * N = P * (E * V * U 0 * N) * P'
section
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
variable (s : K.Sc) [FInProof intermediateFieldInProof_9 s] [K.submoduleInProof_25 s D.L 0] [mulIdentity s m 0] (Q) (r : Fin D.n → FlipCondition m ℝ) (ψ a : FlipCondition m ℝ) [CsImpl ℝ s Q 20] [CsImpl ℝ s r 0] [CsImpl ℝ s ψ 0] [CsImpl ℝ s a 0]
theorem logDetGt : logDet intermediateFieldInProof_9 s (fun _ u => MatrixSubgroupCondition_2 D Q u) 90 := by
  have : logDet intermediateFieldInProof_9 s (fun _ (p : FlipCondition D.n ℝ × FlipCondition D.n ℝ) => matrixInProof_2 Q p.1 p.2) 40 := by unfold matrixInProof_2; exact logDet.up inferInstance (by decide)
  have := this.comp₂
  unfold MatrixSubgroupCondition_2; exact logDet.up inferInstance (by decide)
theorem modularFormDiscriminant_2 (t : FlipCondition D.n ℝ) [CsImpl ℝ s t 0] : logDet intermediateFieldInProof_9 s (fun _ E => Ci r a t E) 90 := by
  have : logDet intermediateFieldInProof_9 s (fun _ Y => Zd r a t Y) 40 := by unfold Zd; exact logDet.up inferInstance (by decide)
  have := this.comp
  unfold Ci; exact logDet.up inferInstance (by decide)
theorem derivationSubmodule (t : Fin 2 → FlipCondition D.n ℝ) [CsImpl ℝ s t 0] : logDet intermediateFieldInProof_9 s (fun _ c => polynomialMvPolynomial_6 D Q r ψ a t c) 200 := by
  have : logDet intermediateFieldInProof_9 s (fun _ (p : FlipCondition D.n ℝ × FlipCondition m ℝ) => KInProof r ψ a p.1 p.2) 40 := by unfold KInProof; exact logDet.up inferInstance (by decide)
  have := this.comp₂
  have := (logDetGt Q s).comp
  have := fun i => (modularFormDiscriminant_2 s r a (t i)).comp
  unfold polynomialMvPolynomial_6; exact logDet.up inferInstance (by decide)
end
variable {ρ : Fin D.n → FlipCondition m ℚ} {ψ a : FlipCondition m ℚ} {z A : FlipCondition m ℝ} {t : Fin 2 → FlipCondition D.n ℚ} {e : Fin 2 → FlipCondition m ℚ} (d : CardSubMembershipCondition ρ ψ a y z t e)
theorem cardIdentityEqZero {t Y} : Zd (fun i => matrixInProof_6 (ρ i)) (matrixInProof_6 a) (matrixInProof_6 t) Y ↔ ZcImpl ρ a Y t := ⟨fun h => ⟨(h 0).1, fun x => (h x).2⟩, fun h x => ⟨h.1, h.2 x⟩⟩
include d
theorem aevalMemSubmodule (i) : AutomorphicForms.StarCastGtCondition D (matrixInProof_6 (t i)) :=
  ⟨⟨isUnit_det_of_right_inverse (sumIffAeval d.pair.1 i), matrixIdentity_14 (d.pair.1.inv i).1.2.2⟩, (d.pair.1.inv i).1.2.2.2⟩
theorem ofRealEqOne {i} (h : g ∈ subgroupInProof_4 D) (k : g * matrixInProof_6 (t i) = matrixInProof_6 (t i) * g) (u : Lift ρ ψ a g A) :
    Ci (fun i => matrixInProof_6 (ρ i)) (matrixInProof_6 a) (matrixInProof_6 (t i)) (A * matrixInProof_6 (e i) * A⁻¹) := fun Y => by
  have q := d.pair.1
  refine ⟨matrixIdentity_372 q u i, cardIdentityEqZero.2 ((show ZcImpl ρ a (matrixInProof_6 (e i)) (t i) from ⟨singleIdentity q i, fun x f => ((sourceInProof.mvPolynomialIffCommute (R := ℝ) q i x).1 f).symm⟩).cjImpl u (mulEqOne_8 q h u)
    (cardEqA h).1 (continuousAtGtOfReal (cardEqA h).2 k)), fun z => ?_⟩
  replace z := (cardIdentityEqZero.1 z).cjImpl (mulEqOne_8 q h u) u (cardEqA h).2 k
  have : matrixInProof_6 (e i) * _ = _ * matrixInProof_6 (e i) := xMemW_2 (W := (Subalgebra.centralizer ℝ {matrixInProof_6 (e i)}).toSubmodule)
    (S := (fun b => (b, b)) '' insert a {b | ∃ x, t i *ᵥ x = x ∧ b = ∑ k, x k • ρ k}) (fun c h => by
      rintro _ rfl
      exact Commute.map (d.cenImpl i c (h _ ⟨a, .inl rfl, rfl⟩) fun x f => h _ ⟨_, .inr ⟨x, f, rfl⟩, rfl⟩).symm matrixInProof_82) (x := A⁻¹ * Y * A) (by
      rintro _ ⟨_, rfl | ⟨x, f, rfl⟩, rfl⟩
      exacts [z.1, show _ * matrixInProof_6 _ = matrixInProof_6 _ * _ from matrixEqElimCard (ρ := ρ) x ▸ z.2 _ ((matrixIdentity_8 _ x).trans (congrArg isAdicCompleteIdeal f))]) _ rfl
  simpa only [mul_assoc, (mulEqDet q u).2.1, mul_one, ← mul_assoc A A⁻¹, one_mul] using congrArg (A * · * A⁻¹) this
theorem signIdentity : ∀ᶠ c in atTop, polynomialMvPolynomial_6 D (D.summableGtExp y) (fun i => matrixInProof_6 (ρ i)) (matrixInProof_6 ψ) (matrixInProof_6 a) (fun i => matrixInProof_6 (t i)) c := by
  have q := d.pair.1
  have hy := d.cut.existsMvPolynomialIdeal.2.2.2
  have p := TorCondition.posDefInProof hy
  have singleMembership := fun i => submoduleFgSpanIffFgSpanFinset_2 (S := {E | Ci (fun i => matrixInProof_6 (ρ i)) (matrixInProof_6 a) (matrixInProof_6 (t i)) E}) (fun _ h => (h 0).1) fun _ h y k => (h y).2.2 (k 0).2.1
  have c := (continuousLinearMapProj_2 ρ).continuous_of_finiteDimensional
  obtain ⟨valuationSubringRatFunc_4, h₀, O₁, h₁, hO⟩ := mem_nhds_prod_iff.1 ((eventually_all_finite (singleMembership 0)).2 fun N _ => (eventually_all_finite (singleMembership 1)).2 fun E _ =>
    ((show Continuous fun x : MatrixMvPolynomialCondition D.n ℝ × MatrixMvPolynomialCondition D.n ℝ => E * exp (-continuousLinearMapProj_2 ρ x.2) * exp (continuousLinearMapProj_2 ρ x.1) * N from ((continuous_const.mul
      (continuousExp.comp (c.comp continuous_snd).neg)).mul (continuousExp.comp (c.comp continuous_fst))).mul continuous_const).tendsto'
        (0, 0) (E * N) (by simp)).eventually (mulIdentity_896 _))
  choose η hValuePos_3 hη using fun i => isAlgClosedDistinct p (mulIdentity_299 (aevalMemSubmodule d i) (sumIffAeval q i) ((isOpenMemTarget (inter_mem h₀ h₁)).and
    (((show Continuous fun u : FlipCondition D.n ℝ => D.summableGtExp y * u + (D.summableGtExp y * u)ᵀ by fun_prop).tendsto' 1 _ (by
      rw [mul_one, show (D.summableGtExp y)ᵀ = _ from p.1])).eventually (SymplecticEmbeddings.posDefInProof_13 (p.add p)))))
  refine (eventually_all.2 fun i => eventually_ge_atTop (η i)⁻¹).mono fun c k l h => ?_
  choose u o e using fun i => hη i _ (fun w => (inv_mul_le_iff₀ (hValuePos_3 i)).1 ((mul_le_mul_of_nonneg_right (k i) (Bc.valueNonneg_24 hy _)).trans
    ((h i).2.2 w))) (h i).1 (h i).2.1
  choose x o' e' using fun i => (o i).2.1 (connectedComponentInSubsetIsClosed (o i).1).1
  exact ⟨u, fun i => exp (elimCard_3 ρ (x i)), exp (-elimCard_3 ρ (x 1)), fun i => ⟨existsIsRelPrimePderiv hy (o i).1 ((o i).2.2 (by
    rw [transpose_add, transpose_transpose, add_comm])), fun w => have := e' i ▸ liftExp q (x i); ⟨this.1, this.2.1, this.2.2 w⟩, e i⟩,
    mul_eq_one_comm.1 (expEqOne_2 _), fun N E a b => hO (Set.mk_mem_prod (o' 0).1 (o' 1).2) N a E b⟩

omit d in
theorem subringMembership {F : ℕ → ℕ} (grImpl : submoduleCompletion F) : ValuationSubringPolynomialCondition F := fun D m ρ ψ a y z t e R b sl matrixInProof_60 ay al d => by
  have : K.submoduleInProof_25 (cardGt b) D.L 0 := ⟨⟨sl.1, fun i j k => show _ ≤ (R : ℤ) by simpa [ad, Pi.single_apply] using sl.2 i j k⟩⟩
  have : mulIdentity (cardGt b) m 0 := ⟨matrixInProof_60⟩
  have : CsImpl ℝ (cardGt b) y 0 := ⟨ay⟩
  have : CsImpl ℝ (cardGt b) (D.summableGtExp y) 20 := ⟨integralBound (cardGt b) 20⟩
  have : CsImpl ℝ (cardGt b) (fun i => matrixInProof_6 (ρ i)) 0 := ⟨fun j => al (.inl j)⟩
  have : CsImpl ℝ (cardGt b) (matrixInProof_6 ψ) 0 := ⟨fun j => al (.inr (.inl j))⟩
  have : CsImpl ℝ (cardGt b) (matrixInProof_6 a) 0 := ⟨fun j => al (.inr (.inr (.inl j)))⟩
  have : CsImpl ℝ (cardGt b) (fun i => matrixInProof_6 (t i)) 0 := ⟨fun j => al (.inr (.inr (.inr (.inl j))))⟩
  have primrecGtUnpair_2 := (ForAllDataInProof.mvPolynomialEqLam (PureShimuraBounds.A 1 R) (b.trans (lt_ack_right 6 R).le)).1 _ (addSubmonoidImp b (h := derivationSubmodule _ (cardGt b) _ _ _ _)) (signIdentity d).frequently (F R) (Nat.cast_le.2
    ((Function.monotone_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) (by omega : 2 ≤ 9) R).trans (grImpl.le R)))
  obtain ⟨p, mp, p0, pp, gen⟩ := d.gen
  have q := d.pair.1
  refine ⟨p, mp, p0, pp, fun g A h => ?_⟩
  obtain ⟨u, U, V, k, lieLeNorm, r₄⟩ := primrecGtUnpair_2 (fun i => g i * matrixInProof_6 (t i) * (g i)⁻¹) fun i => by
    have m := (h i).1
    have s : g i * matrixInProof_6 (t i) * (g i)⁻¹ * (g i * matrixInProof_6 (t i) * (g i)⁻¹) = 1 := by
      rw [mul_assoc, mul_assoc (g i) _ _⁻¹, ← mul_assoc _⁻¹, (cardEqA m).2, one_mul, mul_assoc, ← mul_assoc (matrixInProof_6 _), sumIffAeval q, one_mul, (cardEqA m).1]
    exact ⟨⟨isUnit_det_of_right_inverse s, MvPolynomialIsHomogeneousCondition.mul (MvPolynomialIsHomogeneousCondition.mul (connectedComponentInSubsetIsClosed m).1.2 (aevalMemSubmodule d i).1.2) (connectedComponentInSubsetIsClosed (subgroupMembership m)).1.2⟩, s, (h i).2.2⟩
  have mu : ∀ i, u i ∈ subgroupInProof_4 D := fun i => let ⟨_, _, _, a, b, c, f, e⟩ := (k i).1
    e ▸ mulMemSubgroup (finrankEqProd d.cut.existsMvPolynomialIdeal.2.2.2 a c) (finrankEqProd d.cut.existsMvPolynomialIdeal.2.2.2 b f)
  have lieSubalgebraLieSpan : ∀ i, Lift ρ ψ a (u i) (U i) := fun i => ⟨((k i).2.1 0).1, ((k i).2.1 0).2.1, fun x => ((k i).2.1 x).2.2⟩
  obtain ⟨c, C, w⟩ : ∃ (c : Fin 2 → _) (C : Fin 2 → _), ∀ i, c i ∈ subgroupInProof_4 D ∧ c i * matrixInProof_6 (t i) = matrixInProof_6 (t i) * c i ∧ Lift ρ ψ a (c i) (C i) ∧ A i = U i * C i :=
    ⟨_, _, fun i => ⟨mulMemSubgroup (subgroupMembership (mu i)) (h i).1, by
      rw [← mul_assoc, ← continuousAtGtOfReal (cardEqA (mu i)).2 (k i).2.2.symm, mul_assoc, mul_assoc, mul_assoc, (cardEqA (h i).1).2, mul_one],
      liftIdentity_2 (mulEqOne_8 q (mu i) (lieSubalgebraLieSpan i)) (h i).2.1, by rw [← mul_assoc, (mulEqDet q (lieSubalgebraLieSpan i)).2.1, one_mul]⟩⟩
  choose matrixInProof_8 k v e₁ using w
  have r₁ := evalNeBall (E := fun i => matrixInProof_6 (e i)) (fun i => (mulEqDet q (v i)).1) (mulIdentity_34 (v 0).2.1 mp)
  have r₂ := evalNeBall (E := fun i => C i * matrixInProof_6 (e i) * (C i)⁻¹) (fun i => (mulEqDet q (lieSubalgebraLieSpan i)).1) (mulIdentity_34 (lieSubalgebraLieSpan 0).2.1 mp)
  have r₃ := gen c C fun i => ⟨matrixInProof_8 i, k i, .of_mul_eq_one _ (mulEqDet q (v i)).2.1, (v i).2.1, fun j => by
    rw [← elimCardEqMatrix, (v i).2.2, mulVec_single_one]; rfl⟩
  have c₀ := ofRealEqOne d (matrixInProof_8 0) (k 0) (v 0)
  obtain ⟨P, P', r₅⟩ := r₄ (C 0 * matrixInProof_6 (e 0) * (C 0)⁻¹ * p) _ (fun Y => by
    generalize C 0 * matrixInProof_6 (e 0) * (C 0)⁻¹ = E at c₀
    have z := cardIdentityEqZero.1 (c₀ 0).2.1
    exact ⟨by rw [mul_assoc, ← mul_assoc p, ← mulIdentity_34 z.1 mp, mul_assoc _ p, pp, ← mul_assoc, (c₀ 0).1], cardIdentityEqZero.2 ⟨z.1.mul_left (mulIdentity_34 rfl mp).symm,
      fun x f => (z.2 x f).mul_left (mulIdentity_34 (commuteElimCard q x) mp).symm⟩, fun k => Commute.mul_left ((c₀ Y).2.2 k) (mulIdentity_34 (k 0).1 mp).symm⟩)
    (ofRealEqOne d (matrixInProof_8 1) (k 1) (v 1))
  have r₆ := (congrArg rank r₅).trans_le ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))
  simp only [e₁, Matrix.mul_inv_rev, ← inv_eq_left_inv lieLeNorm, mul_assoc] at r₁ r₂ r₃ r₆ ⊢
  omega

end PureShimuraBounds.submoduleInProof_47.CommuteDiagonalDiagonalMapTheory
