import P.IntegralShimuraModels.IntegralAffineCharts.MatrixSubmoduleMatrixCondition
import P.IntegralShimuraModels.IntegralAffineCharts.InclusionLeSupLeft
import P.IntegralShimuraModels.AutomorphicGradedModel.SubtypeApplyValuationLeOneIff

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralAffineCharts.logLeSubmodule
open PureShimura.matrixInProof_3 DetIdentityAlgAlgebraicNumbersToData Subring
open GradedRingModels (subgroupInProof SubgroupMatRangeMatData Is)
open GradedRingModels.subgroupInProof (injectiveInProof_4 isFractionRingRingEquivOfRingEquivEq smulInvSmulMulIdentityEq mulIdentity_26 fIdentity_3 totalDegreeLeC diagonalIdentity matrixInProof_130 matrixAlgebraMap matrixGam gamEqMonomial gamEqF gEqZero_2 fIdentity_2 subgroupRingAut)
open IntegralLieConnections (Val)
open MBImpl (MatrixZModCondition)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s : DepTauCardDepData} {K : dualNumber} {T : subgroupInProof} {o : SubgroupMatRangeMatData T D} {m : T.AlgebraicNumbersMatrixIntermediate} {ε : m.κ ≃ Fin (C.r 3)} {W : DetIdentityAlgAlgebraicNumbersToData D C s K}
  {ψ : W.F ≃+* T.F} {f f' z : T.R} {j j' M : ℕ} {g : T.G} {x : T.X} {a b : W.F} {i : Fin (C.r 3)} {e : T.R →+* W.F}
  {V : ValuationSubring ℂ} {A : Subgroup T.G} {y : MatrixMvPolynomialCondition D.n ℝ}

theorem totalDegreeLeA (h : T.matrixInProof_16 j f) (h' : T.matrixInProof_16 j f') : T.matrixInProof_16 j (f + f') := fun s x => by simp only [map_add, h s x, h' s x, mul_add]
theorem singleEqDiagonal_2 : T.matrixInProof_16 0 1 := fun s x => by simp
theorem matrixInProof_788 : T.matrixInProof_16 j 0 := fun s x => by simp
theorem matrixInProof_301 (h : T.matrixInProof_16 1 z) (n : ℕ) : T.matrixInProof_16 n (z ^ n) := by have := diagonalIdentity h n; rwa [one_mul] at this
theorem matrixInProof_580 (n : f' ≠ 0) (h' : T.matrixInProof_16 j' f') (h : T.matrixInProof_16 (j + j') (f * f')) : T.matrixInProof_16 j f := by
  have e : T.gam f = Polynomial.monomial j f := mul_right_cancel₀ (b := Polynomial.monomial j' f') (by simpa using n) (by
    rw [Polynomial.monomial_mul_monomial, ← gamEqMonomial h, map_mul, gamEqMonomial h'])
  have := matrixGam f j
  rwa [e, Polynomial.coeff_monomial_same] at this
theorem valueNeZero_63 (n : f ≠ 0) : T.ι f ≠ 0 := (map_ne_zero_iff _ injectiveInProof_4).2 n
theorem algebraMapNeZero_6 (n : T.ev x f ≠ 0) : f ≠ 0 := fun e => n (by rw [e, map_zero])
theorem fMemBot_4 (f : T.R) : f ∈ T.aevalEqU ⊥ := fun g m => by rw [Subgroup.mem_bot.1 m, map_one]; rfl
theorem mvPolynomialEqEval (a : T.F) : ∃ j p q, T.matrixInProof_16 j p ∧ T.matrixInProof_16 j q ∧ q ≠ 0 ∧ T.φ a * T.ι q = T.ι p := by
  obtain ⟨j, p, q, u, v, w⟩ := (T.rangeIff _).1 ⟨a, rfl⟩
  by_cases c : q = 0
  · exact ⟨0, 0, 1, matrixInProof_788, singleEqDiagonal_2, one_ne_zero, by simp [w, c]⟩
  · exact ⟨j, p, q, u, v, c, by rw [w, div_mul_cancel₀ _ (valueNeZero_63 c)]⟩
theorem evalDistinct_2 {S : Subring T.R} (co : ∀ f ∈ S, ∀ j, (T.gam f).coeff j ∈ S) (z : S) (z1Impl : T.matrixInProof_16 1 z.1) (b : S) :
    ∃ (N : ℕ) (b' : S), T.matrixInProof_16 N b'.1 ∧ ∀ (X : Type) [CommRing X] (v : S →+* X), v z = 1 → v b' = v b := by
  have e : ∑ j ∈ Finset.range ((T.gam b.1).natDegree + 1), (⟨_, co _ b.2 j⟩ : S) = b := Subtype.ext (by
    simpa [Polynomial.eval_eq_sum_range] using gamEqF b.1)
  refine ⟨(T.gam b.1).natDegree, ∑ j ∈ Finset.range ((T.gam b.1).natDegree + 1), ⟨_, co _ b.2 j⟩ * z ^ ((T.gam b.1).natDegree - j),
    Finset.sum_induction _ (fun c : S => T.matrixInProof_16 _ c.1) (fun _ _ => totalDegreeLeA) matrixInProof_788 fun j k => ?_, fun X _ v u => .trans ?_ (congrArg v e)⟩
  · have := totalDegreeLeC (matrixGam b.1 j) (matrixInProof_301 z1Impl ((T.gam b.1).natDegree - j))
    rwa [Nat.add_sub_cancel' (Finset.mem_range_succ_iff.1 k)] at this
  · simp only [map_sum, map_mul, map_pow, u, one_pow, mul_one]
theorem matIdentity_7 {d : ℕ} {α : FlipCondition D.n ℚ} (o : SubgroupMatRangeMatData T D) (h : DenEqvCondition D D d α) : ∃ g, o.mat g = α := (o.inj.2 α).2 ⟨d, h⟩
theorem subMembershipMat (L : MatrixZModCondition (D' := D) o 1 M A) : g ∈ A ↔ ∃ γ ∈ D.subMembership M, o.mat g = isAlgebraicIff γ.1 := by
  simpa only [Matrix.one_mul, Matrix.mul_one] using L g
theorem maxIdentitySubgroup (L : MatrixZModCondition (D' := D) o 1 M A) {γ : memPts D.n} (h : γ ∈ D.subMembership M) : ∃ g ∈ A, o.mat g = isAlgebraicIff γ.1 :=
  let ⟨g, u⟩ := matIdentity_7 o (subMembershipAddIff h); ⟨g, (subMembershipMat L).2 ⟨γ, h, u⟩, u⟩
theorem isTranscendenceBasisNeMul (L : MatrixZModCondition (D' := D) o 1 M A) : a ∈ W.subringInProof M ↔ ∀ g ∈ A, W.π (o.mat g) a = a := subringIffSubMembership.trans
  ⟨fun h _ k => let ⟨γ, u, v⟩ := (subMembershipMat L).1 k; v ▸ h γ u, fun h _ k => let ⟨g, u, v⟩ := maxIdentitySubgroup L k; v ▸ h g u⟩
theorem xLePow_26 (h : Is o 1 C 3 m) (v : PrimesPminLogPminData M) (L : MatrixZModCondition (D' := D) o 1 M A) : A ≤ m.Γ := fun _ k =>
  let ⟨γ, u, w⟩ := (subMembershipMat L).1 k; (subMembershipMat h.subMembership).2 ⟨γ, subMembershipLePow v.2 u, w⟩
theorem subringSubMembership (h : Is o 1 C 3 m) (v : PrimesPminLogPminData M) (L : MatrixZModCondition (D' := D) o 1 M A) : m.subringInProof A :=
  ⟨(o.op A).2 ⟨M, v.1, fun _ γ u w => (subMembershipMat L).2 ⟨γ, u, w⟩⟩, xLePow_26 h v L, ⟨fun g k c => by
    obtain ⟨γ, u, w⟩ := (subMembershipMat L).1 k
    obtain ⟨δ, u', w'⟩ := (subMembershipMat h.subMembership).1 c.2
    obtain ⟨γ', p, q⟩ := mulIdentity_275 (M := M) (subMembershipAddIff u') (δ := γ) (by simpa using u)
    refine (subMembershipMat (g := c.1 * g.1 * c.1⁻¹) L).2 ⟨γ', p, ?_⟩
    rw [← w, ← w'] at q
    rw [map_mul, map_mul]
    exact (congrArg (· * o.mat c.1⁻¹) q).trans (by rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one])⟩⟩
theorem existsSubMembershipMat (o : SubgroupMatRangeMatData T D) (M : ℕ) : ∃ A, MatrixZModCondition (D' := D) o 1 M A :=
  ⟨⟨⟨⟨{g | ∃ γ ∈ D.subMembership M, o.mat g = isAlgebraicIff γ.1}, fun ⟨γ, u, w⟩ ⟨δ, u', w'⟩ => ⟨γ * δ, mul_mem u u', by rw [map_mul, w, w', mulIdentity_35]⟩⟩,
    1, one_mem _, (map_one _).trans matrixEqOne_5.symm⟩, fun ⟨γ, u, w⟩ => ⟨γ⁻¹, inv_mem u, by
      rw [← invEqRightInvMemPtsEq, ← w]; exact (Matrix.inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm⟩⟩,
    fun g => by simp only [Matrix.one_mul, Matrix.mul_one]; rfl⟩
theorem inj (ψ : W.F ≃+* T.F) (h : T.φ (ψ a) = T.φ (ψ b)) : a = b := ψ.injective (T.φ.injective h)
def MatrixIffCondition (ψ : W.F ≃+* T.F) (z : T.R) (e : T.R →+* W.F) : Prop := z ≠ 0 ∧ ∀ j f, T.matrixInProof_16 j f → T.φ (ψ (e f)) = T.ι f / T.ι z ^ j
theorem MatrixIffCondition.iff (h : MatrixIffCondition ψ z e) (d : T.matrixInProof_16 j f) : T.φ (ψ a) * T.ι z ^ j = T.ι f ↔ e f = a := by
  rw [← eq_div_iff (pow_ne_zero _ (valueNeZero_63 h.1)), ← h.2 j f d]
  exact ⟨fun u => (inj ψ u).symm, fun u => u ▸ rfl⟩
theorem MatrixIffCondition.ackMembership (h : MatrixIffCondition ψ z e) (d : T.matrixInProof_16 1 z) : e z = 1 := (h.iff d).1 (by simp)

variable (t : periodPair_4 o m ε W ψ)
include t
theorem zzImpl (g g' : T.G) (l i) : T.φ (ψ (W.ζ (o.mat g) l / W.ζ (o.mat g') i)) =
    T.ι (T.ρ g⁻¹ (m.z (ε.symm l))) / T.ι (T.ρ g'⁻¹ (m.z (ε.symm i))) := by
  rw [map_div₀, map_div₀, ← t.subringInProof_18, ← t.subringInProof_18, mul_div_mul_right _ _ (valueNeZero_63 T.hNeInProof_2.1)]
theorem z1Impl (g : T.G) (l i) : T.φ (ψ (W.ζ (o.mat g) l / W.ζ 1 i)) = T.ι (T.ρ g⁻¹ (m.z (ε.symm l))) / T.ι (m.z (ε.symm i)) := by
  have := zzImpl t g 1 l i
  rwa [map_one o.mat, inv_one, map_one T.ρ] at this
theorem rangeIdentity_3 (i l) : T.φ (ψ (W.f i l)) = T.ι (m.z (ε.symm l)) / T.ι (m.z (ε.symm i)) := by
  have := z1Impl t 1 l i
  rwa [map_one o.mat, inv_one, map_one T.ρ] at this
theorem iffMapNeZeroIffMulIdentity : W.ζ 1 i ≠ 0 ↔ m.z (ε.symm i) ≠ 0 := by
  have := t.subringInProof_18 1 i
  rw [map_one o.mat, inv_one, map_one T.ρ, AlgEquiv.one_apply] at this
  rw [← map_ne_zero_iff _ injectiveInProof_4 (x := m.z _), ← this]
  simp [T.hNeInProof_2.1]
theorem inlEqOne (n : W.ζ 1 i ≠ 0) : ∃ e, MatrixIffCondition ψ (m.z (ε.symm i)) e :=
  let ⟨e, h⟩ := GradedRingModels.subgroupInProof.inlEqOne (m.z1Impl _) ((iffMapNeZeroIffMulIdentity t).1 n)
  ⟨ψ.symm.toRingHom.comp e, h.1, fun j f d => (congrArg T.φ (ψ.apply_symm_apply _)).trans (h.2 j f d)⟩
theorem matIdentity_6 (u : T.φ (ψ a) * T.ι f' = T.ι f) (g : T.G) : T.φ (ψ (W.π (o.mat g) a)) * T.ι (T.ρ g⁻¹ f') = T.ι (T.ρ g⁻¹ f) := by
  have := congrArg (T.ext (T.ρ g⁻¹).toRingEquiv) u
  rwa [map_mul, isFractionRingRingEquivOfRingEquivEq, isFractionRingRingEquivOfRingEquivEq, ← t.pi] at this
variable (h : MatrixIffCondition ψ (m.z (ε.symm i)) e)
include h
theorem algebraMapIdentity_203 (c : AlgebraicNumbersImpl) : e (algebraMap _ _ c) = algebraMap _ _ c := (h.iff (matrixAlgebraMap c)).1 (by rw [t.cs, pow_zero, mul_one])
theorem injRangeIdentityEq (l) : e (m.z (ε.symm l)) = W.f i l := inj ψ (by rw [h.2 1 _ (m.z1Impl _), rangeIdentity_3 t, pow_one])
theorem toSubringMembership_6 : ∀ f ∈ m.A V ⊤, e f ∈ W.Z V.toSubring i := m.powBoundInProof_5 (S := (W.Z V.toSubring i).comap e)
  (fun c u => show e _ ∈ _ from (algebraMapIdentity_203 t h c).symm ▸ le_sup_left (a := coeffEqSupport _ _) (supportedMembership u))
  fun k => show e (m.z k) ∈ W.Z _ i by rw [← ε.symm_apply_apply k, injRangeIdentityEq t h]; exact leSupRightSubsetClosureMem _
theorem toSubringMembership_5 (u : IsIntegral (m.A V ⊤) f) : e f ∈ W.toSubringIff (W.Z V.toSubring i) := u.map_of_comp_eq (e.restrict _ _ (toSubringMembership_6 t h)) e rfl
theorem submoduleSystemIdentity_26 (k : g ∈ m.Γ) (f : T.R) : W.π (o.mat g) (e f) = e (T.ρ g⁻¹ f) := by
  obtain ⟨N, c, u, rfl⟩ := T.grImpl f
  simp only [map_sum]
  refine Finset.sum_congr rfl fun j _ => ((h.iff (matrixInProof_130 (u j))).1 ?_).symm
  have := matIdentity_6 t ((congrArg _ (map_pow T.ι _ j)).trans ((h.iff (u j)).2 rfl)) g
  rwa [map_pow, m.fMembership_2 _ _ (inv_mem k), map_pow] at this
theorem toSubringValuationBound (v : PrimesPminLogPminData M) (L : MatrixZModCondition (D' := D) o 1 M A) : ∀ f ∈ m.B V A, e f ∈ W.B V.toSubring M i := fun f u =>
  ⟨(isTranscendenceBasisNeMul L).2 fun g k => by rw [submoduleSystemIdentity_26 t h (xLePow_26 t.is.1 v L k), (m.valuationBound_12.1 u).1 _ (inv_mem k)], toSubringMembership_5 t h (m.valuationBound_12.1 u).2⟩
theorem matrixEqA_5 (u : a ∈ W.Z V.toSubring i) : ∃ j, ∃ f ∈ m.A V ⊤, T.matrixInProof_16 j f ∧ e f = a := by
  obtain ⟨f, k, rfl⟩ := sBound_2 (S := (m.A V ⊤).map e) (powLeAdd_2 fun c v => ⟨_, m.supportedMembership v, algebraMapIdentity_203 t h c⟩) (fun l => ⟨_, m.lamMembership V _, injRangeIdentityEq t h l⟩) u
  obtain ⟨N, b, p, q⟩ := evalDistinct_2 (fun _ => m.gamMemTop) ⟨_, m.lamMembership V (ε.symm i)⟩ (m.z1Impl _) ⟨f, k⟩
  exact ⟨N, b, b.2, p, q _ (e.comp (Subring.subtype _)) (h.ackMembership (m.z1Impl _))⟩
theorem isIntegralEqA (u : a ∈ W.toSubringIff (W.Z V.toSubring i)) : ∃ j f, IsIntegral (m.A V ⊤) f ∧ T.matrixInProof_16 j f ∧ e f = a := by
  obtain ⟨n, v⟩ := existsIsIntegral_3 (S := (m.A V ⊤).map T.ι) ⟨_, m.lamMembership V (ε.symm i), rfl⟩ (isIntegralInProof_61 (T.φ.comp ψ.toRingHom) (fun s k => isIntegralGtPow (by
    obtain ⟨j, f, p, q, r⟩ := matrixEqA_5 t h k
    exact ⟨j, f, p, ((mul_comm _ _).trans ((h.iff q).2 r)).symm⟩)) u)
  have v' : IsIntegral (m.A V ⊤) (T.ι (m.z (ε.symm i)) ^ n * T.φ (ψ a)) :=
    v.map_of_comp_eq ((m.A V ⊤).equivMapOfInjective T.ι injectiveInProof_4).symm.toRingHom (.id _) (RingHom.ext fun b =>
      congrArg Subtype.val (((m.A V ⊤).equivMapOfInjective T.ι injectiveInProof_4).apply_symm_apply b))
  obtain ⟨f, r⟩ := IsIntegrallyClosed.isIntegral_iff.1 (v'.tower_top (A := T.R))
  obtain ⟨j, p, q, dp, dq, q0, w⟩ := mvPolynomialEqEval (ψ a)
  have d : T.matrixInProof_16 n f := matrixInProof_580 q0 dq (by
    rw [show f * q = m.z (ε.symm i) ^ n * p from injectiveInProof_4 (by rw [map_mul, map_mul, r, mul_assoc, w, map_pow])]
    exact totalDegreeLeC (matrixInProof_301 (m.z1Impl _) n) dp)
  exact ⟨n, f, isIntegral_algebraMap_iff.1 (r.symm ▸ v'), d, (h.iff d).1 ((mul_comm _ _).trans r.symm)⟩
theorem toSubringMatrix (v : PrimesPminLogPminData M) (L : MatrixZModCondition (D' := D) o 1 M A) (u : a ∈ W.B V.toSubring M i) : ∃ j, ∃ f ∈ m.B V A, T.matrixInProof_16 j f ∧ e f = a := by
  obtain ⟨j, f, p, q, rfl⟩ := isIntegralEqA t h u.2
  refine ⟨j, f, m.valuationBound_12.2 ⟨fun g k => injectiveInProof_4 (((h.iff (matrixInProof_130 q)).2 ?_).symm.trans ((h.iff q).2 rfl)), p⟩, q, rfl⟩
  rw [← (isTranscendenceBasisNeMul L).1 u.1 _ (inv_mem k), submoduleSystemIdentity_26 t h (xLePow_26 t.is.1 v L (inv_mem k)), inv_inv]
omit t h
theorem sumMemMap : SubMembershipIsFormCondition := fun _ _ _ _ _ _ m _ _ _ _ _ _ t _ _ n _ =>
  let ⟨_, h⟩ := inlEqOne t n
  ⟨⟨fun u => let ⟨j, f, p, q, r⟩ := matrixEqA_5 t h u; ⟨j, f, p, q, (h.iff q).2 r⟩, fun ⟨_, f, p, q, r⟩ => (h.iff q).1 r ▸ toSubringMembership_6 t h f p⟩,
    ⟨fun u => let ⟨j, f, p, q, r⟩ := isIntegralEqA t h u; ⟨j, f, m.valuationBound_12.2 ⟨fMemBot_4 f, p⟩, q, (h.iff q).2 r⟩,
      fun ⟨_, _, p, q, r⟩ => (h.iff q).1 r ▸ toSubringMembership_5 t h (m.valuationBound_12.1 p).2⟩, fun _ _ v L =>
    ⟨fun u => let ⟨j, f, p, q, r⟩ := toSubringMatrix t h v L u; ⟨j, f, p, q, (h.iff q).2 r⟩, fun ⟨_, f, p, q, r⟩ => (h.iff q).1 r ▸ toSubringValuationBound t h v L f p⟩⟩

end PureShimura.IntegralAffineCharts.logLeSubmodule
