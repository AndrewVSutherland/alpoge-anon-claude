import P.InvariantKernelsAndNorms.TraceFormEmbeddings.CommuteSelfMemAdjoinSingleton
import P.InvariantKernelsAndNorms.TraceFormEmbeddings.CommuteRank
import P.InvariantKernelsAndNorms.TraceFormEmbeddings.TraceSumGet

set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.CentralizerPairTheory
open Matrix NormedSpace Filter Topology TraceFormEmbeddings PureShimura.L PureShimura.GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory
open W (aevalIff_2 matrixInProof_6 TrdegOverCondition_2 IsStarProjectionCondition subgroupInProof_4 Pair PrimeMatrixCondition matrixInProof_7)
open InvariantKernel (instValuationSubringMax CardSubMembershipCondition)
open InvariantKernel.A
variable {D D₀ : Dt} {m : ℕ} {ρ : Fin D.n → FlipCondition m ℚ} {ψ a : FlipCondition m ℚ} {z A A' Y : FlipCondition m ℝ} {t : Fin 2 → FlipCondition D.n ℚ} {e : Fin 2 → FlipCondition m ℚ}
  {g g' : FlipCondition D.n ℝ} {y : MatrixMvPolynomialCondition D.n ℝ}

theorem continuousExp : Continuous (exp : FlipCondition m ℝ → FlipCondition m ℝ) := by open scoped Matrix.Norms.Operator in exact exp_continuous
theorem cardEqA (h : g ∈ subgroupInProof_4 D) : g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 := ⟨mul_nonsing_inv _ (connectedComponentInSubsetIsClosed h).1.1, nonsing_inv_mul _ (connectedComponentInSubsetIsClosed h).1.1⟩
theorem adjoinEqTop {P : FlipCondition D.n ℝ → Prop} (o : P 1) (k : ∀ g x, P g → P (exp (ad D.L ℝ x) * g)) : ∀ g ∈ subgroupInProof_4 D, P g :=
  vMemW isPreconnected_connectedComponentIn subset_rfl oneMemSubgroup univ_mem (fun g _ x _ _ => ⟨k g x, fun u => by
    simpa only [← mul_assoc, matrixMapNegEq, mul_eq_one_comm.1 (expEqOne_2 (ad D.L ℝ x)), one_mul] using k _ (-x) u⟩) o
theorem continuousAtGtOfReal {n : ℕ} {A B C : FlipCondition n ℝ} (i : A⁻¹ * A = 1) (h : A * B = C * A) : A⁻¹ * C = B * A⁻¹ := by
  rw [← mul_one (_ * C), ← mul_eq_one_comm.1 i, mul_assoc, ← mul_assoc C, ← h, ← mul_assoc, ← mul_assoc, i, one_mul]
theorem evalNeBall {U E : Fin 2 → FlipCondition m ℝ} {p : FlipCondition m ℝ} (i : ∀ j, (U j)⁻¹ * U j = 1) (c : U 0 * p = p * U 0) :
    (U 0 * E 0 * (U 0)⁻¹ * p).rank = (E 0 * p).rank ∧
      (U 1 * E 1 * (U 1)⁻¹ * (U 0 * E 0 * (U 0)⁻¹ * p)).rank = (E 1 * (U 1)⁻¹ * U 0 * E 0 * p).rank := by
  have l := fun B : FlipCondition m ℝ => rank_mul_eq_left_of_isUnit_det _ B (isUnit_det_of_right_inverse (i 0))
  have r := fun j (B : FlipCondition m ℝ) => rank_mul_eq_right_of_isUnit_det _ B (isUnit_det_of_left_inverse (i j))
  rw [mul_assoc _ _ p, continuousAtGtOfReal (i 0) c, ← mul_assoc, ← mul_assoc, l, l]
  simp only [mul_assoc, r, and_self]
variable (ρ a Y) in
def ZcImpl (t : FlipCondition D.n ℚ) : Prop := Commute Y (matrixInProof_6 a) ∧ ∀ x, matrixInProof_6 t *ᵥ x = x → Commute Y (elimCard_3 ρ x)
theorem ZcImpl.cjImpl {t} (h : ZcImpl ρ a Y t) (u : Lift ρ ψ a g A) (u' : Lift ρ ψ a g' A') (i : g * g' = 1) (c : g' * matrixInProof_6 t = matrixInProof_6 t * g') :
    ZcImpl ρ a (A * Y * A') t := ⟨(Commute.mul_left u.2.1 h.1).mul_left u'.2.1, fun x f => show _ = _ by
  rw [mul_assoc, u'.2.2, ← mul_assoc, mul_assoc A, (h.2 _ (by rw [mulVec_mulVec, ← c, ← mulVec_mulVec, f])).eq, ← mul_assoc, u.2.2,
    mulVec_mulVec, i, one_mulVec, mul_assoc, mul_assoc, mul_assoc]⟩
section
variable (p : Pair D m ρ ψ a z t e)
include p
theorem mulEqOne_8 (h : g ∈ subgroupInProof_4 D) (u : Lift ρ ψ a g A) : Lift ρ ψ a g⁻¹ A⁻¹ := have i := mulEqDet p u
  ⟨by rw [← congrArg (A⁻¹ᵀ * · * A⁻¹) u.1, mul_assoc, mul_assoc, i.2.1, mul_one, ← mul_assoc, ← transpose_mul, i.2.1, transpose_one, one_mul],
    continuousAtGtOfReal i.1 u.2.1, fun x => continuousAtGtOfReal i.1 (by rw [u.2.2, mulVec_mulVec, (cardEqA h).1, one_mulVec])⟩
theorem singleIdentity (i) : Commute (matrixInProof_6 (e i)) (matrixInProof_6 a) := Commute.map (p.inv i).2.2.2.2.2.1.symm matrixInProof_82
theorem eeImpl (i) : matrixInProof_6 (e i) * matrixInProof_6 (e i) = matrixInProof_6 (e i) := (map_mul matrixInProof_82 _ _).symm.trans (congrArg matrixInProof_82 (p.inv i).2.2.2.1)
theorem sumIffAeval (i) : matrixInProof_6 (t i) * matrixInProof_6 (t i) = 1 := (map_mul matrixInProof_82 _ _).symm.trans ((congrArg matrixInProof_82 (p.inv i).2.1).trans (map_one matrixInProof_82))
theorem matrixIdentity_372 (u : Lift ρ ψ a g A) (i) : A * matrixInProof_6 (e i) * A⁻¹ * (A * matrixInProof_6 (e i) * A⁻¹) = A * matrixInProof_6 (e i) * A⁻¹ := by
  rw [mul_assoc, mul_assoc A _ A⁻¹, ← mul_assoc A⁻¹, (mulEqDet p u).1, one_mul, mul_assoc, ← mul_assoc (matrixInProof_6 _), eeImpl p]
end
theorem algebraMapIdentity (d : CardSubMembershipCondition ρ ψ a y z t e) : ∃ p ∈ Algebra.adjoin ℝ {matrixInProof_6 a}, p ≠ 0 ∧ p * p = p ∧ ∃ η > 0, ∀ (g : Fin 2 → _) (A : Fin 2 → FlipCondition m ℝ),
    (∀ i, g i ∈ subgroupInProof_4 D ∧ Lift ρ ψ a (g i) (A i) ∧ ∀ u, instValuationSubringMax D y ((g i * matrixInProof_6 (t i) * (g i)⁻¹ - matrixInProof_6 (t i)) *ᵥ u) ≤ η * instValuationSubringMax D y u) →
    (A 0 * matrixInProof_6 (e 0) * (A 0)⁻¹ * p).rank ≤ (A 1 * matrixInProof_6 (e 1) * (A 1)⁻¹ * (A 0 * matrixInProof_6 (e 0) * (A 0)⁻¹ * p)).rank + 2 := by
  obtain ⟨p, mp, p0, pp, gen⟩ := d.gen
  have q := d.pair.1
  let 𝓔 : Fin 2 → Set (FlipCondition m ℝ) := fun i => {E | ∃ c C, c ∈ subgroupInProof_4 D ∧ c * matrixInProof_6 (t i) = matrixInProof_6 (t i) * c ∧ Lift ρ ψ a c C ∧ E = C * matrixInProof_6 (e i) * C⁻¹}
  have singleMembership : ∀ i, (𝓔 i).Finite := fun i => submoduleFgSpanIffFgSpanFinset_2 (by rintro _ ⟨c, C, -, -, u, rfl⟩; exact matrixIdentity_372 q u i) (by
    rintro _ ⟨c, C, h, k, u, rfl⟩ _ ⟨c', C', h', k', u', rfl⟩
    have z := ((show ZcImpl ρ a (matrixInProof_6 (e i)) (t i) from ⟨singleIdentity q i, fun x f => ((sourceInProof.mvPolynomialIffCommute (R := ℝ) q i x).1 f).symm⟩).cjImpl u' (mulEqOne_8 q h' u') (cardEqA h').1
      (continuousAtGtOfReal (cardEqA h').2 k')).cjImpl (mulEqOne_8 q h u) u (cardEqA h).2 k
    generalize C' * matrixInProof_6 (e i) * C'⁻¹ = Y at z
    have : matrixInProof_6 (e i) * _ = _ * matrixInProof_6 (e i) := xMemW_2 (W := (Subalgebra.centralizer ℝ {matrixInProof_6 (e i)}).toSubmodule)
      (S := (fun b => (b, b)) '' insert a {b | ∃ x, t i *ᵥ x = x ∧ b = ∑ k, x k • ρ k}) (fun c h => by
        rintro _ rfl
        exact Commute.map (d.cenImpl i c (h _ ⟨a, .inl rfl, rfl⟩) fun x f => h _ ⟨_, .inr ⟨x, f, rfl⟩, rfl⟩).symm matrixInProof_82) (x := C⁻¹ * Y * C) (by
        rintro _ ⟨_, rfl | ⟨x, f, rfl⟩, rfl⟩
        exacts [z.1, show _ * matrixInProof_6 _ = matrixInProof_6 _ * _ from matrixEqElimCard (ρ := ρ) x ▸ z.2 _ ((matrixIdentity_8 _ x).trans (congrArg isAdicCompleteIdeal f))]) _ rfl
    simpa only [mul_assoc, (mulEqDet q u).2.1, mul_one, ← mul_assoc C C⁻¹, one_mul] using congrArg (C * · * C⁻¹) this)
  have c := (continuousLinearMapProj_2 ρ).continuous_of_finiteDimensional
  obtain ⟨valuationSubringRatFunc_4, h₀, O₁, h₁, hO⟩ := mem_nhds_prod_iff.1 ((eventually_all_finite (singleMembership 0)).2 fun E₀ _ => (eventually_all_finite (singleMembership 1)).2 fun E₁ _ =>
    ((show Continuous fun x : MatrixMvPolynomialCondition D.n ℝ × MatrixMvPolynomialCondition D.n ℝ => E₁ * exp (-continuousLinearMapProj_2 ρ x.2) * exp (continuousLinearMapProj_2 ρ x.1) * E₀ * p from (((continuous_const.mul
      (continuousExp.comp (c.comp continuous_snd).neg)).mul (continuousExp.comp (c.comp continuous_fst))).mul continuous_const).mul continuous_const).tendsto'
        (0, 0) (E₁ * (E₀ * p)) (by simp [mul_assoc])).eventually (rankBound_2 _))
  have aevalMemSubmodule : ∀ i, AutomorphicForms.StarCastGtCondition D (matrixInProof_6 (t i)) := fun i =>
    ⟨⟨isUnit_det_of_right_inverse (sumIffAeval q i), matrixIdentity_14 (q.inv i).1.2.2⟩, (q.inv i).1.2.2.2⟩
  choose η hValuePos_3 hη using fun i => isAlgClosedDistinct (TorCondition.posDefInProof d.cut.existsMvPolynomialIdeal.2.2.2) (mulIdentity_299 (aevalMemSubmodule i) (sumIffAeval q i) (isOpenMemTarget (inter_mem h₀ h₁)))
  refine ⟨p, mp, p0, pp, min (η 0) (η 1), lt_min (hValuePos_3 0) (hValuePos_3 1), fun g A h => ?_⟩
  have : ∀ i, ∃ x ∈ valuationSubringRatFunc_4 ∩ O₁, ∃ c C, c ∈ subgroupInProof_4 D ∧ c * matrixInProof_6 (t i) = matrixInProof_6 (t i) * c ∧ Lift ρ ψ a c C ∧ A i = exp (elimCard_3 ρ x) * C := fun i => by
    obtain ⟨m, l, k⟩ := h i
    have s : g i * matrixInProof_6 (t i) * (g i)⁻¹ * (g i * matrixInProof_6 (t i) * (g i)⁻¹) = 1 := by
      rw [mul_assoc, mul_assoc (g i) _ _⁻¹, ← mul_assoc _⁻¹, (cardEqA m).2, one_mul, mul_assoc, ← mul_assoc (matrixInProof_6 _), sumIffAeval q, one_mul, (cardEqA m).1]
    obtain ⟨u, ⟨mu, o⟩, e⟩ := hη i _ (fun u => (k u).trans (mul_le_mul_of_nonneg_right (by fin_cases i <;> simp) (Bc.valueNonneg_24 d.cut.existsMvPolynomialIdeal.2.2.2 u)))
      ⟨isUnit_det_of_right_inverse s, MvPolynomialIsHomogeneousCondition.mul (MvPolynomialIsHomogeneousCondition.mul (connectedComponentInSubsetIsClosed m).1.2 (aevalMemSubmodule i).1.2) (connectedComponentInSubsetIsClosed (subgroupMembership m)).1.2⟩ s
    obtain ⟨x, o', rfl⟩ := o (connectedComponentInSubsetIsClosed mu).1
    exact ⟨x, o', _, _, mulMemSubgroup (subgroupMembership mu) m, by
      rw [← mul_assoc, ← continuousAtGtOfReal (cardEqA mu).2 e.symm, mul_assoc, mul_assoc, mul_assoc, (cardEqA m).2, mul_one], liftIdentity_2 (mulEqOne_8 q mu (liftExp q x)) l, by
      rw [← mul_assoc, (mulEqDet q (liftExp q x)).2.1, one_mul]⟩
  choose x o c C matrixInProof_8 k u e₁ using this
  have r₁ := evalNeBall (E := fun i => matrixInProof_6 (e i)) (fun i => (mulEqDet q (u i)).1) (mulIdentity_34 (u 0).2.1 mp)
  have r₂ := evalNeBall (E := fun i => C i * matrixInProof_6 (e i) * (C i)⁻¹) (fun i => (mulEqDet q (liftExp q (x i))).1) (mulIdentity_34 (liftExp q (x 0)).2.1 mp)
  have r₃ := gen c C fun i => ⟨matrixInProof_8 i, k i, .of_mul_eq_one _ (mulEqDet q (u i)).2.1, (u i).2.1, fun j => by
    rw [← elimCardEqMatrix, (u i).2.2, mulVec_single_one]; rfl⟩
  have r₄ := hO (Set.mk_mem_prod (o 0).1 (o 1).2) _ ⟨_, _, matrixInProof_8 0, k 0, u 0, rfl⟩ _ ⟨_, _, matrixInProof_8 1, k 1, u 1, rfl⟩
  simp only [e₁, Matrix.mul_inv_rev, Matrix.exp_neg, ← castInProof_3, mul_assoc] at r₁ r₂ r₃ r₄ ⊢
  omega

theorem subringMatrixIdentityEq_2 (h : g ∈ subgroupInProof_4 D) (w) : instValuationSubringMax D (g *ᵥ y) (g *ᵥ w) = instValuationSubringMax D y w := by
  rw [instValuationSubringMax, AutomorphicForms.P.matrixIdentity_77 (connectedComponentInSubsetIsClosed h).1, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec, mul_assoc,
    (cardEqA h).2, mul_one, one_mulVec, instValuationSubringMax]
theorem polynomialMvPolynomial {n n' : ℕ} {L : LieLattice n} {L' : LieLattice n'} {π : Matrix (Fin n) (Fin n') ℝ} {y y'} (h : ad L ℝ y * π = π * ad L' ℝ y') :
    matrixInProof_21 L y * π = π * matrixInProof_21 L' y' := by
  simp only [matrixInProof_21, pow_two, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, h, Matrix.mul_assoc]
theorem subalgebraMatrixTraceIdentityLe (hy : y ∈ D.X) (c : subalgebraMatrix D g) (i : g * g = g) (w) : instValuationSubringMax D y (g *ᵥ w) ≤ instValuationSubringMax D y w := by
  have k : ∀ {f}, subalgebraMatrix D f → f * f = f → instValuationSubringMax D y (f *ᵥ w) = w ⬝ᵥ D.summableGtExp y *ᵥ f *ᵥ w := fun c i => by
    rw [instValuationSubringMax, TorCondition.traceIdentity_2, TorCondition.traceIdentity_2, mulVec_mulVec w, polynomialMvPolynomial (c y), ← mulVec_mulVec, traceIdentity, traceIdentity, c.ad, c.ad, ← c w, mul_assoc,
      ← mul_assoc _ _ (ad _ _ _), i]
  have := Bc.valueNonneg_24 hy ((1 - g) *ᵥ w)
  rw [k (fun x => by rw [mul_sub, sub_mul, c x, mul_one, one_mul]) (by simp [mul_sub, sub_mul, i]), sub_mulVec, one_mulVec, mulVec_sub,
    dotProduct_sub, ← k c i] at this
  exact sub_nonneg.1 this
variable {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {s : Matrix (Fin D₀.n) (Fin D.n) ℝ} (c : matrixInProof_40 D g) (S : Sc D₀ D (g * matrixInProof_4 ι) g s)
include S
theorem finiteDimensionalAdjoin : s * (g * matrixInProof_4 ι) * s = s := by rw [Matrix.mul_assoc, S.psImpl, S.starIdentity_2]
theorem matrixIdentity_447 (x) : ad D₀.L ℝ (s *ᵥ x) * (s * (g * matrixInProof_4 ι)) = ad D₀.L ℝ (s *ᵥ x) := by rw [S.pm.1, ← S.pm.1.ad, mulVec_mulVec, finiteDimensionalAdjoin S]
include c
theorem mulIdentity_421 (x) : s * ad D.L ℝ x = ad D₀.L ℝ (s *ᵥ x) * s := by
  rw [← matrixIdentity_447 S, S.pm.1, Matrix.mul_assoc s, Matrix.mul_assoc s, ← S.ad, mulVec_mulVec, S.psImpl, c.1.ad, ← Matrix.mul_assoc, S.starIdentity_2]
theorem aevalIffEqMatrix (y u) : instValuationSubringMax D (aevalIff_2 ι y) ((g * matrixInProof_4 ι) *ᵥ u) = instValuationSubringMax D₀ y ((s * (g * matrixInProof_4 ι)) *ᵥ u) := by
  have : ad D.L ℝ (aevalIff_2 ι y) * (g * matrixInProof_4 ι) = g * matrixInProof_4 ι * ad D₀.L ℝ y := by
    rw [← S.epImpl, ← Matrix.mul_assoc, c.1, ← c.1.ad, show g *ᵥ aevalIff_2 ι y = _ from mulVec_mulVec y g (matrixInProof_4 ι), S.ad, Matrix.mul_assoc,
      Matrix.mul_assoc _ (ad _ _ _), S.pm.1, ← Matrix.mul_assoc, ← Matrix.mul_assoc _ s, S.psImpl]
  rw [instValuationSubringMax, instValuationSubringMax, TorCondition.traceIdentity_2, TorCondition.traceIdentity_2, mulVec_mulVec u (matrixInProof_21 _ _), mulVec_mulVec u (matrixInProof_21 _ _), polynomialMvPolynomial this, polynomialMvPolynomial (S.pm.1 y), ← mulVec_mulVec u _ (matrixInProof_21 _ _),
    ← mulVec_mulVec u _ (matrixInProof_21 _ _),
    traceIdentity, traceIdentity, S.ad, S.ad, S.pm.1.ad, S.pm.1.ad, ← Matrix.mul_assoc, trace_mul_comm]
  simp only [Matrix.mul_assoc]
theorem signIdentity_2 {y} (h : y ∈ D₀.X) (h' : aevalIff_2 ι y ∈ D.X) {B : FlipCondition D.n ℝ} {η : ℝ} (hValuePos_3 : 0 ≤ η) (k : ∀ v, instValuationSubringMax D (aevalIff_2 ι y) (B *ᵥ v) ≤ η * instValuationSubringMax D (aevalIff_2 ι y) v)
    (u) : instValuationSubringMax D₀ y ((s * B * (g * matrixInProof_4 ι)) *ᵥ u) ≤ η * instValuationSubringMax D₀ y u := by
  rw [← mulVec_mulVec, ← mulVec_mulVec _ s, ← finiteDimensionalAdjoin S, ← mulVec_mulVec _ _ s, ← aevalIffEqMatrix c S, mulVec_mulVec _ _ s, S.psImpl]
  exact ((subalgebraMatrixTraceIdentityLe h' c.1 c.2.1 _).trans (k _)).trans (mul_le_mul_of_nonneg_left (aevalIffEqMatrix c S y u ▸ subalgebraMatrixTraceIdentityLe h S.pm.1 S.pm.2.1 u) hValuePos_3)

end PureShimura.FixedLocusForms.CentralizerPairTheory
