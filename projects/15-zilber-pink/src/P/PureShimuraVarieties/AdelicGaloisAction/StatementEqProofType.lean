import P.PureShimuraVarieties.AdelicGaloisAction.MkIffToZModPow
import P.SiegelModularVarieties.AnalyticZeroLoci.ZeroLocusAntiMonoZeroLocus
import P.SiegelModularVarieties.AnalyticZeroLoci.Congr

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicPlaces.M
open Matrix PureShimura.AdelicGaloisAction PureShimura.Z.subringInProof Filter Topology
open MvPolynomial (eval X zeroLocus vanishingIdeal eval_X eval_C aeval)
open SiegelModularVarieties (IdealIndRenameBindData)
open SiegelModularVarieties.F (totalDegreeEqAeval AlgebraicNumbersImpl ClosedConditionDimCondition_2)

section
variable {ι A : Type} [Fintype ι]
lemma isClosedInProof_13 {E : Set (ι → ℂ)} (h : ∀ e ∈ E, ∃ h, eval e h ≠ 0 ∧ ∀ z, ZcImpl E z → eval z h ≠ 0 → z ∈ E) {z : ι → ℂ} (hz : ZcImpl E z) :
    z ∈ closure E := by
  have pr : ∀ y : ι → ℂ, (RingHom.ker (eval y)).IsPrime := fun y => RingHom.ker_isPrime _
  obtain ⟨P, p1, p2⟩ := Ideal.exists_minimalPrimes_le (I := vanishingIdeal ℂ E) (J := RingHom.ker (eval z)) fun p u => hz p u
  obtain ⟨g, g1, g2⟩ := Z.A.jLeQ p1
  obtain ⟨e, e1, e2⟩ : ∃ e ∈ E, eval e g ≠ 0 := by
    by_contra! w
    exact g1 (p1.1.2 w)
  obtain ⟨f, f1, f2⟩ := h e e1
  exact closure_mono (fun y u => f2 y (fun Q q => u.1 Q (p1.1.2 q)) u.2)
    (Z.A.zeroLocusSubsetClosure p1.1.1 (fun w => f1 (g2 _ (pr e) (fun _ u => u e e1) e2 w)) fun _ u => p2 u)
omit [Fintype ι] in
lemma tendstoGtEval {K : Type} [Field K] (ν : AbsoluteValue K ℝ) {l : Filter A} {e : A → ι → K} {z : ι → K}
    (h : ∀ i, Tendsto (fun a => ν (e a i - z i)) l (𝓝 0)) (P : MvPolynomial ι K) :
    Tendsto (fun a => ν (eval (e a) P - eval z P)) l (𝓝 0) := by
  letI := ν.toNormedField
  exact tendsto_iff_norm_sub_tendsto_zero.1 ((P.continuous_eval.tendsto z).comp
    (tendsto_pi_nhds.2 fun i => tendsto_iff_norm_sub_tendsto_zero.2 (h i)))
lemma mvPolynomialIffHyperfilter (ν : AbsoluteValue ℂ ℝ) (𝒰 : Ultrafilter A) {e : A → ι → ℂ} (b : ∀ i, ∃ B, ∀ᶠ a in (𝒰 : Filter A), ν (e a i) ≤ B)
    {F : Set (ι → ℂ)} (f : F.Finite) (h : ∀ z, (∀ P, Tendsto (fun a => ν (eval (e a) P)) 𝒰 (𝓝 0) → eval z P = 0) → z ∈ F) :
    ∃ z ∈ F, ∀ i, Tendsto (fun a => ν (e a i - z i)) 𝒰 (𝓝 0) := by
  have valuationLePow : ∀ P, ∃ B, ∀ᶠ a in (𝒰 : Filter A), ν (eval (e a) P) ≤ B := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => exact ⟨ν c, .of_forall fun a => by rw [eval_C]⟩
    | add P Q p q =>
      obtain ⟨⟨B, p⟩, B', q⟩ := p, q
      exact ⟨B + B', (p.and q).mono fun a k => by rw [map_add]; exact (ν.add_le _ _).trans (add_le_add k.1 k.2)⟩
    | mul_X P i p =>
      obtain ⟨⟨B, p⟩, B', q⟩ := p, b i
      exact ⟨B * B', (p.and q).mono fun a k => by
        rw [map_mul (eval _), eval_X, map_mul]; exact mul_le_mul k.1 k.2 (ν.nonneg _) ((ν.nonneg _).trans k.1)⟩
  have sq : ∀ P Q (B : ℝ), (∀ᶠ a in (𝒰 : Filter A), ν (eval (e a) P) ≤ B * ν (eval (e a) Q)) →
      Tendsto (fun a => ν (eval (e a) Q)) 𝒰 (𝓝 0) → Tendsto (fun a => ν (eval (e a) P)) 𝒰 (𝓝 0) := fun P Q B k t =>
    squeeze_zero' (.of_forall fun _ => ν.nonneg _) k (mul_zero B ▸ t.const_mul B)
  let J : Ideal (MvPolynomial ι ℂ) := ⟨⟨⟨{P | Tendsto (fun a => ν (eval (e a) P)) 𝒰 (𝓝 0)}, fun p q => squeeze_zero
    (fun _ => ν.nonneg _) (fun _ => by rw [map_add]; exact ν.add_le _ _) (add_zero (0 : ℝ) ▸ Tendsto.add p q)⟩, by simp⟩,
    fun P Q => (valuationLePow P).elim fun B k => sq _ Q B (k.mono fun a k => by
      rw [smul_eq_mul, map_mul (eval _), map_mul]; exact mul_le_mul_of_nonneg_right k (ν.nonneg _))⟩
  have o : 1 ∉ J := fun k : Tendsto _ _ _ => by simp at k
  have pr : J.IsPrime := ⟨(Ideal.ne_top_iff_one J).2 o, fun {P Q} k => or_iff_not_imp_left.2 fun n => by
    obtain ⟨δ, d, n⟩ : ∃ δ > 0, ¬ ∀ᶠ a in (𝒰 : Filter A), ν (eval (e a) P) < δ := by
      by_contra! w
      exact n (tendsto_order.2 ⟨fun _ c => .of_forall fun _ => c.trans_le (ν.nonneg _), w⟩)
    exact sq Q _ δ⁻¹ ((Ultrafilter.eventually_not.2 n).mono fun a c => by
      rw [map_mul (eval _), map_mul, le_inv_mul_iff₀ d]; exact mul_le_mul_of_nonneg_right (not_lt.1 c) (ν.nonneg _)) k⟩
  obtain ⟨z, m, le⟩ := (pr.inf_le' (s := f.toFinset) (f := fun z => RingHom.ker (eval z))).1 fun P k => Z.A.zeroLocusIff pr o fun y hy _ =>
    Finset.inf_le (f := fun z => RingHom.ker (eval z)) (f.mem_toFinset.2 (h y hy)) k
  refine ⟨z, f.mem_toFinset.1 m, fun i => ?_⟩
  have : Tendsto _ _ _ := le (show X i - MvPolynomial.C (z i) ∈ RingHom.ker (eval z) by simp)
  simpa only [map_sub, eval_X, eval_C] using this
lemma coeffEqSupport {B : Type} (𝒰 : Ultrafilter A) {f : A → B} {S : Set B} (h : S.Finite) (m : ∀ a, f a ∈ S) :
    ∃ a₀, ∀ᶠ a in (𝒰 : Filter A), f a = f a₀ := by
  obtain ⟨b, -, k⟩ := (𝒰.eventually_exists_mem_iff (P := fun b a => f a = b) h).1 (.of_forall fun a => ⟨_, m a, rfl⟩)
  obtain ⟨a, rfl⟩ := k.exists
  exact ⟨a, k⟩
lemma aMemV_3 {V : ValuationSubring ℂ} (h : ∀ q : ℚ, (q : ℂ) ∈ V) {a : ℂ} (m : IsAlgebraic ℚ a) : a ∈ V :=
  (IsIntegrallyClosed.isIntegral_iff.1 (m.isIntegral.map_of_comp_eq (T := V) ((algebraMap ℚ ℂ).codRestrict V h) (RingHom.id ℂ)
    rfl)).elim fun b e => (show b.1 = a from e) ▸ b.2
lemma evalEqZero_14 {V : ValuationSubring ℂ} {s : V.toSubring →+* ℂ} (f : IsAlgebraicPrimeCondition s) (h : ∀ q : ℚ, (q : ℂ) ∈ V) (ξ : ι → V.toSubring) {P}
    (k : ∀ τ : valuationSubringArithmeticAction, (∀ a ∈ AlgebraicNumbersImpl, τ a = a) → eval (fun j => τ (ξ j)) P = 0) : eval (fun j => s (ξ j)) P = 0 := by
  refine Z.aevalEqZero_12.2 (fun Q q => ?_) P (Z.A.algebraicNumbersRange ι _ P k)
  let φ : AlgebraicNumbersImpl →+* V.toSubring := (algebraMap AlgebraicNumbersImpl ℂ).codRestrict _ fun a => aMemV_3 h (Z.A.isAlgebraicAlgebraMap a)
  have e := MvPolynomial.eval₂_comp_left s φ ξ Q
  rw [show MvPolynomial.eval₂ φ ξ Q = 0 from Subtype.ext ((MvPolynomial.eval₂_comp_left V.toSubring.subtype φ ξ Q).trans q), map_zero,
    show s.comp φ = algebraMap AlgebraicNumbersImpl ℂ from RingHom.ext fun a => f _ (Z.A.isAlgebraicAlgebraMap a)] at e
  exact e.symm
end

variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {σ τ : valuationSubringArithmeticAction} {x x' y y' : MatrixMvPolynomialCondition D.n ℝ} {u w : ℕ → FlipCondition D.n ℤ} {M : ℕ} {c₀ : Fin (C.r M)} {c₁ : Fin (C.r 3)}
variable (c₀ c₁) in
def E1Impl : Set (Fin (C.r M) ⊕ Fin (C.r 3) → ℂ) :=
  {e | ∃ x ∈ D.X, C.θ M x c₀ ≠ 0 ∧ C.θ 3 x c₁ ≠ 0 ∧ e = Sum.elim (totalDegreeEqAeval (C.θ M) c₀ x) (totalDegreeEqAeval (C.θ 3) c₁ x)}
section
variable (M0 : 0 < M) (M3Impl : 3 ∣ M)
include M0 M3Impl
lemma statement_eq_proof_type (m : C.SrcTgtCoreConditionToRData σ y y' u) (c₀ : Fin (C.r M)) : ∃ P : Fin (C.r M) → MvPolynomial (Fin (C.r M) ⊕ Fin (C.r M)) ℂ,
    ∀ τ : valuationSubringArithmeticAction, τ (C.ζ M) = σ (C.ζ M) → ∀ x ∈ D.X, C.θ M x c₀ ≠ 0 → ((∀ k, eval (Sum.elim (fun i => τ (totalDegreeEqAeval (C.θ M) c₀ x i))
      (totalDegreeEqAeval (C.θ M) c₀ x)) (P k) = 0) ↔ (linExpSym C).CoreConditionGeneralPosition τ u M x x) := by
  obtain ⟨A, a, h⟩ := C.lin M σ y y' u M0 M3Impl m
  obtain ⟨u', -, i⟩ := C.inv _ _ _ _ m
  refine ⟨fun k => ∑ l, MvPolynomial.C (A k l) * X (.inr l) - (∑ l, MvPolynomial.C (A c₀ l) * X (.inr l)) * X (.inl k),
    fun τ z x hx n => ?_⟩
  have ex := C.ex M (τ.trans σ.symm) M0 M3Impl (σ.symm_apply_eq.2 z)
  obtain ⟨x₂, t, m₁, t1⟩ := ex.1 x hx
  obtain ⟨-, h₂, s, s0, e₂⟩ := ex.2 _ _ _ m₁ t1
  obtain ⟨x₃, v, m₂, v1⟩ := (h x₂ h₂).1
  obtain ⟨s', s1, e₃⟩ := (h x₂ h₂).2 _ _ m₂ v1
  have m₃ := C.mul _ _ _ _ _ _ _ m₁ m₂
  rw [show (τ.trans σ.symm).trans σ = τ from RingEquiv.ext fun _ => σ.apply_symm_apply _] at m₃
  have c₃ : expSym M (v M * t M) (u M) := mul_one (u M) ▸ expSym_5 v1 t1
  have h₃ := (C.wf _ _ _ _ m₃).2.1
  have n' := (map_ne_zero τ).2 n
  obtain ⟨r, tendstoGtAtTop, e⟩ : ∃ r : ℂ, r ≠ 0 ∧ A *ᵥ C.θ M x₃ = r • fun i => τ (totalDegreeEqAeval (C.θ M) c₀ x i) :=
    ⟨s' * σ s * τ (C.θ M x c₀), mul_ne_zero (mul_ne_zero s1 ((map_ne_zero σ).2 s0)) n', e₃.trans (funext fun i => by
      simp only [e₂, Pi.smul_apply, smul_eq_mul, map_mul, RingEquiv.trans_apply, RingEquiv.apply_symm_apply, totalDegreeEqAeval, map_div₀]
      field_simp)⟩
  simp only [map_sub, map_sum, map_mul, eval_C, eval_X, Sum.elim_inl, Sum.elim_inr, sub_eq_zero]
  refine Iff.trans (b := IdealIndRenameBindData (C.θ M x₃) (C.θ M x)) ⟨fun k => ?_, fun ⟨q, _, k⟩ => ?_⟩ (((C.base M M0 M3Impl).1.sep _ h₃ _ hx).trans
    ⟨fun ⟨β, g, k⟩ => ⟨_, by simpa only [← k] using ((matrixEqZero_4 D (linExpSym C) _ _ _ _ m₃).2.2.1 β (subMembershipLePow M3Impl g)).1,
      one_mul (u M) ▸ expSym_5 (zModEqOne g) c₃⟩, fun k => ?_⟩)
  · have q : totalDegreeEqAeval (C.θ M) c₀ x = ((A *ᵥ totalDegreeEqAeval (C.θ M) c₀ x) c₀ / r) • C.θ M x₃ :=
      mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det A).2 a.isUnit) (by
        rw [mulVec_smul, e, smul_smul, div_mul_cancel₀ _ tendstoGtAtTop]; exact funext k)
    generalize (A *ᵥ totalDegreeEqAeval (C.θ M) c₀ x) c₀ / r = b at q
    rw [intermediateFieldIdentity_7, inv_smul_eq_iff₀ n, smul_smul] at q
    exact ⟨_, left_ne_zero_of_mul ((congrFun q c₀).symm.trans_ne n), q⟩
  · have q : A *ᵥ totalDegreeEqAeval (C.θ M) c₀ x = ((C.θ M x c₀)⁻¹ * q * r) • fun i => τ (totalDegreeEqAeval (C.θ M) c₀ x i) := by
      rw [mul_smul, mul_smul, ← e, ← mulVec_smul, ← k, ← mulVec_smul, intermediateFieldIdentity_7]
    exact fun l => (congrFun q l).trans (congrArg (· * _) ((congrFun q c₀).trans (by
      rw [Pi.smul_apply, totalDegreeEqAeval, div_self n, map_one, smul_eq_mul, mul_one])).symm)
  obtain ⟨β, g, _, rfl, k⟩ := (linExpSym C).subMembershipMembership_4 M0 M3Impl (expSym_9 (i M M0)) ⟨_, m₃, c₃⟩ k ⟨1, one_mem _, x, rfl, (AutomorphicForms.P.arithmeticActionEqEval x).symm⟩
  exact ⟨β, g, k⟩
lemma cjImpl (h : ∀ a ∈ AlgebraicNumbersImpl, τ a = a) (m : x ∈ D.X) :
    ∃ x' t, C.SrcTgtCoreConditionToRData τ x x' t ∧ expSym M (t M) 1 ∧ ClosedConditionDimCondition_2 D.X (C.θ M) τ x x' ∧ ClosedConditionDimCondition_2 D.X (C.θ 3) τ x x' := by
  have ex := C.ex M τ M0 M3Impl (h _ (algebraicNumbersMembership C M0 M3Impl))
  obtain ⟨x', t, k1Impl, k2Impl⟩ := ex.1 x m
  exact ⟨x', t, k1Impl, k2Impl, ex.2 _ _ _ k1Impl k2Impl,
    (C.ex 3 τ three_pos dvd_rfl (h _ (algebraicNumbersMembership C three_pos dvd_rfl))).2 _ _ _ k1Impl (C.wf _ _ _ _ k1Impl).2.2.1⟩
lemma ringHomBound (cn : AutomorphicForms.BasisAevalIdentityCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) {z} (h : ZcImpl (E1Impl c₀ c₁) z) (m : y ∈ D.X) (n : C.θ 3 y c₁ ≠ 0) (e : z ∘ .inr = totalDegreeEqAeval (C.θ 3) c₁ y) :
    ∃ γ ∈ D.subMembership 3, C.θ M (arithmeticAction γ y) c₀ ≠ 0 ∧ totalDegreeEqAeval (C.θ M) c₀ (arithmeticAction γ y) = z ∘ .inl := by
  obtain ⟨c, -⟩ := addBound_2 D
  have B := (C.base M M0 M3Impl).1
  obtain ⟨𝒰, hE, le⟩ := mem_closure_iff_ultrafilter.1 (isClosedInProof_13 (by
    rintro _ ⟨x, m, n, n', rfl⟩
    obtain ⟨S, s1, s2⟩ := B.model.aevalIdentity_3 x m
    refine ⟨(∏ i ∈ S, X (.inl i)) * X (.inr c₁), ?_, fun z hz h => ?_⟩
    · simp only [map_mul, map_prod, eval_X]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i w => div_ne_zero (Finset.prod_ne_zero_iff.1 s2 i w) n) (div_ne_zero n' n')
    simp only [map_mul, map_prod, eval_X] at h
    obtain ⟨y, y1Impl, y2, hRLeY⟩ := existsEvalXMapOne B (hz.map .inl (by rintro _ ⟨x, m, n, -, rfl⟩; exact ⟨x, m, n, rfl⟩)) ⟨_, s1, left_ne_zero_of_mul h⟩
    have maxInProof := (inrIdentity_16 cn c subsemiringDep_6 (fun γ g => ⟨γ, subMembershipLePow M3Impl g, (one_mul _).trans (mul_one _).symm⟩) C M0 M3Impl (a := c₁)
      (hz.map id (by rintro _ ⟨x, m, n, -, rfl⟩; exact ⟨x, m, n, rfl, congrArg (totalDegreeEqAeval (C.θ 3) c₁) (nIdentity_2 x).symm⟩)) y1Impl y2 hRLeY).trans
      (congrArg _ (nIdentity_2 y))
    exact ⟨y, y1Impl, y2, (div_ne_zero_iff.1 ((congrFun maxInProof c₁).symm.trans_ne (right_ne_zero_of_mul h))).1, by
      rw [← hRLeY, ← maxInProof]; exact (Sum.elim_comp_inl_inr z).symm⟩) h)
  obtain ⟨q, hq⟩ := Eventually.choice (l := 𝒰.toFilter) (r := fun e x => x ∈ D.X ∧ C.θ M x c₀ ≠ 0 ∧ C.θ 3 x c₁ ≠ 0 ∧
    e = Sum.elim (totalDegreeEqAeval (C.θ M) c₀ x) (totalDegreeEqAeval (C.θ 3) c₁ x)) hE
  have t := tendsto_pi_nhds.1 (tendsto_id'.2 le)
  obtain ⟨T, t1, t2⟩ := (b3Impl C).model.aevalIdentity_3 y m
  obtain ⟨g, x, y1Impl, y2, hRLeY, maxInProof, ofRealInv⟩ := memPtsDistinct c (b3Impl C) three_pos 𝒰 (z := q) (u := z ∘ .inr) (hq.mono fun _ a => ⟨a.1, a.2.2.1⟩)
    ((tendsto_pi_nhds.2 fun i => t (.inr i)).congr' (hq.mono fun _ a => congrArg (· ∘ Sum.inr) a.2.2.2)) t1
    (e ▸ Finset.prod_ne_zero_iff.2 fun i w => div_ne_zero (Finset.prod_ne_zero_iff.1 t2 i w) n)
  obtain ⟨δ, d, rfl⟩ := ((b3Impl C).sep _ m _ y1Impl).1 (lamInProof_9 n maxInProof (congrFun (ofRealInv.trans e)))
  obtain ⟨β, b1Impl, b2Impl⟩ := idealInclusion M0 𝒰 (g := fun e => (g e)⁻¹) (y2.mono fun _ => inv_mem)
  refine ⟨β * δ, mul_mem b1Impl d, ?_⟩
  rw [AutomorphicForms.P.arithmeticActionIdentity]
  refine mulDistinct_3 c B (addSubgroupMembership b1Impl y1Impl) (tendstoGtArithmeticAction b1Impl hRLeY) (x := q) ((hq.and b2Impl).mono fun e a => ⟨a.1.2.1, ?_⟩)
    ((tendsto_pi_nhds.2 fun i => t (.inl i)).congr' (hq.mono fun _ a => congrArg (· ∘ Sum.inl) a.2.2.2))
  have := arithmeticActionInProof_2 B a.2 a.1.1
  rwa [inv_inv, AutomorphicForms.P.arithmeticActionIdentity] at this
lemma imageSubset (m : y ∈ D.X) : ((fun γ => totalDegreeEqAeval (C.θ M) c₀ (arithmeticAction γ y)) '' D.subMembership 3).Finite := by
  have := NeZero.mk M0.ne'
  refine (Set.finite_range fun B => totalDegreeEqAeval (C.θ M) c₀ (arithmeticAction (Classical.epsilon fun γ => γ ∈ D.subMembership 3 ∧ algebraMapEqSingle M γ.1 = B) y)).subset ?_
  rintro _ ⟨γ, g, rfl⟩
  obtain ⟨b, e⟩ := Classical.epsilon_spec (p := fun β => β ∈ D.subMembership 3 ∧ algebraMapEqSingle M β.1 = algebraMapEqSingle M γ.1) ⟨γ, g, rfl⟩
  have := invNeZeroDivEqInvMul (c₀ := c₀) (arithmeticActionInProof_2 (C.base M M0 M3Impl).1 ((subMembershipIff b g).2 (expSymIffCastRingHom.2 e)) (addSubgroupMembership g m))
  rw [← AutomorphicForms.P.arithmeticActionIdentity, inv_mul_cancel_right] at this
  exact ⟨_, this⟩
end

lemma existsIsCompactUnivTendstoSubseq {p n : ℕ} [Fact p.Prime] (g : ℕ → Fin n → Fin n → ℤ_[p]) : ∃ G : FlipCondition n ℤ_[p], ∀ j, ∃ i ≥ j, fractionRingAlgebraMap j (of (g i)) = fractionRingAlgebraMap j G := by
  obtain ⟨G, -, φ, m, t⟩ := isCompact_univ.tendsto_subseq fun i => Set.mem_univ (g i)
  refine ⟨G, fun j => ?_⟩
  obtain ⟨i, a, b⟩ := ((eventually_ge_atTop j).and ((tendsto_iff_norm_sub_tendsto_zero.1 t).eventually_le_const
    (zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) (-j : ℤ)))).exists
  exact ⟨φ i, a.trans (m.id_le i), normIff_7.2 fun k k' => ((norm_le_pi_norm _ k').trans (norm_le_pi_norm (g (φ i) - G) k)).trans b⟩

theorem linearMapMulRight (cn : AutomorphicForms.BasisAevalIdentityCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) : SubmoduleSubalgebraCondition_3 := fun D C p _ V s y y' i r f q m m' h => by
  suffices H : ∀ j, ∃ γ ∈ D.subMembership 3, ∀ (σ σ' : valuationSubringArithmeticAction) (a a' : FlipCondition D.n ℤ_[p]), (∀ z, σ z ∈ V ↔ z ∈ V) →
      (∀ z z' : V.toSubring, σ z = z' → σ' (s z) = s z') → intermediateFieldMatrix C σ y y a → intermediateFieldMatrix C σ' y' y' a' → fractionRingAlgebraMap j (a' * residueIdentity γ.1) = fractionRingAlgebraMap j (residueIdentity γ.1 * a) by
    choose γ g H using H
    obtain ⟨G, k⟩ := existsIsCompactUnivTendstoSubseq fun j => residueIdentity (p := p) (γ j).1
    refine ⟨G, fun j => (k j).elim fun i e => ⟨γ i, g i, powIff_29.2 e.2.symm⟩, fun σ σ' a a' a1 a2 a3 a4Impl => xEqY_32 fun j => ?_⟩
    obtain ⟨i, l, e⟩ := k j
    rw [map_mul, map_mul, ← e, ← map_mul, ← map_mul]
    exact powIffPowDvdPowEq l (H i σ σ' a a' a1 a2 a3 a4Impl)
  intro j
  have M0 := measurableGtMvPolynomial (p := p) (j := j)
  have M3Impl := dvd_mul_right 3 (p ^ j)
  have n : C.θ 3 y i ≠ 0 := fun z => (b3Impl C).model.ne y m (funext fun k => by rw [(h k).1, z, mul_zero]; rfl)
  have n' : C.θ 3 y' i ≠ 0 := fun z => (b3Impl C).model.ne y' m' (funext fun k => by rw [(h k).2, z, mul_zero]; rfl)
  obtain ⟨c₀, n0, b⟩ := finrankIdentityBound V ((C.base _ M0 M3Impl).1.model.ne y m)
  obtain ⟨γ, g, n1, e⟩ := ringHomBound (c₀ := c₀) M0 M3Impl cn addBound_2 (z := fun l => s (Sum.elim (fun k => ⟨_, b k⟩) r l)) (fun P k => evalEqZero_14 f q _ fun τ t => by
    obtain ⟨x, _, -, -, j1Impl, j2Impl⟩ := cjImpl (C := C) M0 M3Impl t m
    exact k _ ⟨x, j1Impl.2.1, (vEqZero_3 j1Impl _).2 n0, (vEqZero_3 j2Impl _).2 n, funext (Sum.rec (mapDivSubMembershipEq j1Impl c₀) fun l =>
      (congrArg τ (eq_div_of_mul_eq n (h l).1.symm)).trans (mapDivSubMembershipEq j2Impl i l))⟩) m' n' (funext fun l => eq_div_of_mul_eq n' (h l).2.symm)
  refine ⟨γ⁻¹, inv_mem g, fun σ σ' a a' a1 a2 a3 a4Impl => ?_⟩
  obtain ⟨u, k, -⟩ := id a3
  obtain ⟨P, hP⟩ := statement_eq_proof_type M0 M3Impl k c₀
  have z0 := (C.base _ M0 M3Impl).2
  have z1Impl : IsAlgebraic ℚ (σ (C.ζ (3 * p ^ j))) := z0.algHom σ.toRingHom.toRatAlgHom
  obtain ⟨v, v1, v2⟩ := (hP σ' ((congrArg σ' (f ⟨_, aMemV_3 q z0⟩ z0).symm).trans ((a2 _ ⟨_, aMemV_3 q z1Impl⟩ rfl).trans (f _ z1Impl))) _
    (addSubgroupMembership g m') n1).1 fun l => by
      refine Eq.trans (congrArg (eval · _) (funext ?_)) (evalEqZero_14 f q (Sum.elim (fun k => ⟨_, (a1 _).2 (b k)⟩) fun k => ⟨_, b k⟩) fun τ t => ?_)
      · exact Sum.rec (fun k => (congrArg σ' (congrFun e k)).trans (a2 _ _ rfl)) (congrFun e)
      obtain ⟨x, w, w1Impl, w2Impl, j1Impl, -⟩ := cjImpl (C := C) M0 M3Impl t m
      obtain ⟨w', submoduleExpSym, submoduleInProof_20⟩ := C.inv _ _ _ _ w1Impl
      refine Eq.trans (congrArg (eval · _) (funext ?_)) ((hP ((τ.symm.trans σ).trans τ) ((congrArg (fun z => τ (σ z))
        (τ.symm_apply_eq.2 (t _ (algebraicNumbersMembership C M0 M3Impl)).symm)).trans (t _ (mem_algebraicClosure_iff.2 z1Impl))) x j1Impl.2.1 ((vEqZero_3 j1Impl _).2 n0)).2
        ⟨_, C.mul _ _ _ _ _ _ _ (C.mul _ _ _ _ _ _ _ submoduleExpSym k) w1Impl, ?_⟩ l)
      · exact Sum.rec (fun k => congrArg (fun z => τ (σ z)) (τ.symm_apply_eq.2 (mapDivSubMembershipEq j1Impl c₀ k).symm).symm) (mapDivSubMembershipEq j1Impl c₀)
      have := expSym_2 (isSymmInProof (expSym_5 expSym_3 w2Impl)) (submoduleInProof_20 _ M0)
      rw [mul_one] at this
      simpa only [one_mul, mul_one] using expSym_5 w2Impl (expSym_5 (expSym_3 (A := u (3 * p ^ j))) this)
  have ackBound_2 := arithmeticActionResidueIdentity g a4Impl
  rw [map_mul _ _ a, expSym_10 a3 k M0 (dvd_mul_left _ _) expSym_3, ← expSym_10 ackBound_2 v1 M0 (dvd_mul_left _ _) v2, ← map_mul, ← mul_assoc,
    ← map_mul, γ.inv_mul, map_one, one_mul]

theorem oneDivPosOfNatDvdMulRight (cn : AutomorphicForms.BasisAevalIdentityCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) : SubMembershipArithmeticAction_10 := fun D C p _ v y i η m n hValuePos_3 => by
  by_contra! H
  choose x x1 x2Impl H using fun k : ℕ => H _ (Nat.one_div_pos_of_nat (n := k))
  obtain ⟨j, hj⟩ := normStrictBound_5 (p := p) (n := D.n) hValuePos_3
  have M0 := measurableGtMvPolynomial (p := p) (j := j)
  have M3Impl := dvd_mul_right 3 (p ^ j)
  have d := dvd_mul_left (p ^ j) 3
  generalize 3 * p ^ j = M at M0 M3Impl d
  have := NeZero.mk M0.ne'
  have B := C.base M M0 M3Impl
  have valuationBound : ∀ k, ∃ c, C.θ M (x k) c ≠ 0 ∧ ∀ l, v.ν (totalDegreeEqAeval (C.θ M) c (x k) l) ≤ 1 := fun k => by
    obtain ⟨c', n'⟩ := Function.ne_iff.1 (B.1.model.ne _ (x1 k))
    have : Nonempty (Fin (C.r M)) := ⟨c'⟩
    obtain ⟨c, h⟩ := Finite.exists_max fun c => v.ν (C.θ M (x k) c)
    exact ⟨c, v.ν.pos_iff.1 ((v.ν.pos n').trans_le (h c')), fun l => (map_div₀ v.ν _ _).trans_le (div_le_one_of_le₀ (h l) (v.ν.nonneg _))⟩
  obtain ⟨c₀, h0⟩ := (hyperfilter ℕ).eventually_exists_iff.1 (.of_forall valuationBound)
  have o : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ 1 := fun k => div_le_one_of_le₀ (le_add_of_nonneg_left k.cast_nonneg) (by positivity)
  have n' : ∀ k, C.θ 3 (x k) i ≠ 0 := fun k z => ((x2Impl k i).trans_le (o k)).ne (by rw [z, div_self n]; simp)
  obtain ⟨_, ⟨_, ⟨γ, g, rfl⟩, rfl⟩, t⟩ := mvPolynomialIffHyperfilter v.ν (hyperfilter ℕ) (e := fun k => Sum.elim (totalDegreeEqAeval (C.θ M) c₀ (x k)) (totalDegreeEqAeval (C.θ 3) i (x k)))
    (Sum.rec (fun l => ⟨1, h0.mono fun k a => a.2 l⟩) fun l => ⟨_, .of_forall fun k => sub_le_iff_le_add.1
      ((v.ν.le_sub _ _).trans ((x2Impl k l).le.trans (o k)))⟩) ((imageSubset (c₀ := c₀) M0 M3Impl m).image (Sum.elim · (totalDegreeEqAeval (C.θ 3) i y))) fun z hz => by
      have e : z ∘ .inr = totalDegreeEqAeval (C.θ 3) i y := funext fun l => sub_eq_zero.1 (by
        have := hz (X (.inr l) - MvPolynomial.C (totalDegreeEqAeval (C.θ 3) i y l))
        simp only [map_sub, eval_X, eval_C] at this
        exact this (squeeze_zero (fun _ => v.ν.nonneg _) (fun k => (x2Impl k l).le)
          (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop)))
      obtain ⟨γ, g, -, e'⟩ := ringHomBound (c₀ := c₀) M0 M3Impl cn addBound_2 (fun P k => hz P (tendsto_const_nhds.congr' (h0.mono fun l a =>
        (v.ν.eq_zero.2 (k _ ⟨_, x1 l, a.1, n' l, rfl⟩)).symm))) m n e
      exact ⟨_, ⟨γ, g, e'⟩, e ▸ Sum.elim_comp_inl_inr z⟩
  have n1 : C.θ M (arithmeticAction γ y) c₀ ≠ 0 := fun z => one_ne_zero (tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (t (.inl c₀))
    (h0.mono fun k a => by simp [totalDegreeEqAeval, z, a.1]))
  choose σ a a' s1 s2 s3Impl s4Impl using fun k => H k _ (inv_mem g)
  have cardGt := fun k => arithmeticActionResidueIdentity g (s2 k)
  have synthInstanceCheckSynthOrder := fun k => arithmeticActionResidueIdentity g (s3Impl k)
  simp only [← AutomorphicForms.P.arithmeticActionIdentity, mul_inv_cancel, AutomorphicForms.P.arithmeticActionEqEval] at synthInstanceCheckSynthOrder
  choose u u1 _ using id cardGt
  choose w w1Impl _ using id synthInstanceCheckSynthOrder
  obtain ⟨k₀, hk⟩ := coeffEqSupport (hyperfilter ℕ) (f := fun k => (σ k (C.ζ M), algebraMapEqSingle M (u k M), algebraMapEqSingle M (w k M)))
    (((minpoly ℚ (C.ζ M)).rootSet_finite ℂ).prod Set.finite_univ) fun k => ⟨Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero B.2.isIntegral,
      (Polynomial.aeval_algHom_apply (σ k).toRingHom.toRatAlgHom _ _).trans (by rw [minpoly.aeval, map_zero])⟩, trivial⟩
  simp only [Prod.mk.injEq] at hk
  obtain ⟨P, hP⟩ := statement_eq_proof_type M0 M3Impl (w1Impl k₀) c₀
  obtain ⟨u', primrecGtUnpair, wittVector⟩ := C.inv _ _ _ _ (u1 k₀)
  obtain ⟨v', v1, v2⟩ := (hP (σ k₀) rfl _ (addSubgroupMembership g m) n1).1 fun l => v.ν.eq_zero.1 (tendsto_nhds_unique_of_eventuallyEq
    tendsto_const_nhds (tendstoGtEval v.ν (l := hyperfilter ℕ) (e := fun k => Sum.elim (fun l => σ k (totalDegreeEqAeval (C.θ M) c₀ (x k) l)) (totalDegreeEqAeval (C.θ M) c₀ (x k)))
      (z := Sum.elim (fun l => σ k₀ (totalDegreeEqAeval (C.θ M) c₀ (arithmeticAction γ y) l)) (totalDegreeEqAeval (C.θ M) c₀ (arithmeticAction γ y))) (Sum.rec (fun l => (t (.inl l)).congr'
        (hk.mono fun k e => (s1 k _).symm.trans (congrArg v.ν ((map_sub _ _ _).trans (congrArg (_ - ·) ((σ k₀).symm_apply_eq.1
          (mapDivSubMembershipEq ((C.ex M ((σ k).trans (σ k₀).symm) M0 M3Impl ((σ k₀).symm_apply_eq.2 e.1)).2 _ _ _ (C.mul _ _ _ _ _ _ _ (u1 k) primrecGtUnpair)
            (expSym_2 (expSym_5 expSym_3 (expSymIffCastRingHom.2 e.2.1)) (wittVector M M0))) c₀ l))))))) fun l => t (.inl l)) (P l))
    ((hk.and h0).mono fun k e => by
      simp only [(hP (σ k) e.1.1 _ (x1 k) e.2.1).2 ⟨_, w1Impl k, expSymIffCastRingHom.2 e.1.2.2⟩ l, zero_sub, v.ν.map_neg]))
  have e := (expSym_10 (synthInstanceCheckSynthOrder k₀) (w1Impl k₀) M0 d expSym_3).trans (expSym_10 (cardGt k₀) v1 M0 d v2).symm
  rw [map_mul, map_mul, map_mul, map_mul, ((γ.isUnit.map residueIdentity).map (fractionRingAlgebraMap j)).mul_right_inj, ((γ⁻¹.isUnit.map residueIdentity).map (fractionRingAlgebraMap j)).mul_left_inj] at e
  obtain ⟨k, k', l⟩ := s4Impl k₀
  exact (hj _ _ e k k').not_ge l

end PureShimura.PadicPlaces.M
