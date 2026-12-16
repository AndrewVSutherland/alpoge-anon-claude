import P.PureShimuraVarieties.GeneralPosition.ForAllDataOverCondition
import P.IntegralShimuraModels.MaximalSpecialFiniteness.CountableToSetAnalyticAtPiIff
import P.PureShimuraVarieties.ShimuraDatumOperations.MulIdentityAndCongrRight
import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.ProductSubmodules2

set_option autoImplicit false
noncomputable section
namespace PureShimura.G
open Matrix MvPolynomial Filter Topology Set PureShimura.MonodromyFramework PureShimura.TorCondition
open SiegelModularVarieties.F (isHomogeneousIdentity totalDegreeEqAeval existsDifferentiableOnMetric aevalIdentity_26)
open SymplecticEmbeddingZilberPink.ToCConjOfRealTheory (subringInProof_2)

theorem hom {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d u => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← h.degree_eq_sum_deg_support u]
  ring
theorem intermediateFieldIdentity_7 {A κ : Type} (θ : A → κ → ℂ) (c₀ : κ) (y : A) : totalDegreeEqAeval θ c₀ y = (θ y c₀)⁻¹ • θ y :=
  funext fun _ => div_eq_inv_mul _ _
theorem fderivGtIdentity_2 {n m : ℕ} (H : FlipCondition n ℂ) (l : Option (Fin m) × Option (Fin m) → FlipCondition n ℂ) (η : Fin m → ℂ) :
    fderivGt (fun a => H * l a) η = H * fderivGt l η := by simp only [fderivGt, Finset.mul_sum, mul_smul_comm]

abbrev subringMvPolynomial (κ : Type) (n m : ℕ) := (Option κ ⊕ (Option (Fin m) × Option (Fin m)) × Fin n × Fin n) ⊕ Fin m ⊕ Fin n × Fin n
def isAlgebraicIff {κ R : Type} [CommRing R] {n m : ℕ} (z : subringMvPolynomial κ n m → R) : FlipCondition n R :=
  ∑ a : Option (Fin m) × Option (Fin m), ((a.1.elim 1 fun i => z (.inr (.inl i))) * a.2.elim 1 fun i => z (.inr (.inl i))) •
    of fun p q => z (.inl (.inr (a, p, q)))
def addSubgroupInProof_5 {κ : Type} {n : ℕ} (m : ℕ) (I : Ideal (MvPolynomial κ ℂ)) (π : FlipCondition n ℂ) : Set (subringMvPolynomial κ n m → ℂ) :=
  {z | z ∘ Sum.inl ∘ Sum.inl ∘ some ∈ zeroLocus ℂ I ∧ (1 - π) * isAlgebraicIff z = 0 ∧ isAlgebraicIff z * (of fun p q => z (.inr (.inr (p, q)))) = π}
theorem evalIffAddSubgroup {κ : Type} {n : ℕ} (m : ℕ) (I : Ideal (MvPolynomial κ ℂ)) (π : FlipCondition n ℂ) :
    ∃ 𝓔 : Set (MvPolynomial (subringMvPolynomial κ n m) ℂ), ∀ z, (∀ f ∈ 𝓔, eval z f = 0) ↔ z ∈ addSubgroupInProof_5 m I π := by
  refine ⟨rename (Sum.inl ∘ Sum.inl ∘ some) '' I ∪ ((range fun p : Fin n × Fin n => ((1 - π).map C * isAlgebraicIff X : FlipCondition n (MvPolynomial (subringMvPolynomial κ n m) ℂ)) p.1 p.2) ∪
    range fun p : Fin n × Fin n => (isAlgebraicIff X * (of fun p q => X (.inr (.inr (p, q)))) - π.map C : FlipCondition n (MvPolynomial (subringMvPolynomial κ n m) ℂ)) p.1 p.2), fun z => ?_⟩
  have e : ∀ p q, eval z (isAlgebraicIff X p q) = isAlgebraicIff z p q := fun p q => by
    simp only [isAlgebraicIff, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, of_apply, eval_X]
    exact Finset.sum_congr rfl fun ⟨a, a'⟩ _ => by cases a <;> cases a' <;> simp
  simp only [mem_union, or_imp, forall_and, forall_mem_image, forall_mem_range, Prod.forall, eval_rename, Matrix.sub_apply π,
    Matrix.mul_apply, Matrix.sub_apply (isAlgebraicIff X * _), map_sub, map_sum, map_mul, e, map_apply, eval_C, of_apply, eval_X, sub_eq_zero]
  exact and_congr Iff.rfl (and_congr Matrix.ext_iff Matrix.ext_iff)

theorem aevalEqEval {σ τ : Type} (x : σ → ℂ) (y : τ → ℂ) (f : MvPolynomial σ ℂ) : eval (Sum.elim x y) (rename Sum.inl f) = eval x f :=
  eval_rename _ _ _
theorem evalIdentity_48 {σ τ : Type} (x : σ → ℂ) (y : τ → ℂ) (f : MvPolynomial τ ℂ) : eval (Sum.elim x y) (rename Sum.inr f) = eval y f :=
  eval_rename _ _ _
def primrecGtUnpair_2 {κ ν : Type} {n : ℕ} (x : κ → ℂ) (H : FlipCondition n ℂ) (l : ν → FlipCondition n ℂ) : κ ⊕ ν × Fin n × Fin n → ℂ :=
  Sum.elim x fun p => (H * l p.1) p.2.1 p.2.2
theorem elimIffZeroLocus {κ : Type} {n m : ℕ} {I : Ideal (MvPolynomial κ ℂ)} {π H : FlipCondition n ℂ} {x : Option κ → ℂ} {l}
    {r : Fin m ⊕ Fin n × Fin n → ℂ} : Sum.elim (primrecGtUnpair_2 x H l) r ∈ addSubgroupInProof_5 m I π ↔ x ∘ some ∈ zeroLocus ℂ I ∧
      (1 - π) * (H * fderivGt l fun i => r (.inl i)) = 0 ∧ (H * fderivGt l fun i => r (.inl i)) * (of fun p q => r (.inr (p, q))) = π := by
  rw [← fderivGtIdentity_2]; rfl
theorem valuationBound {n : ℕ} {H π p : FlipCondition n ℂ} (d : H.det ≠ 0) (x2Impl : π * H * p = H * p) (powBoundInProof_2 : p * H⁻¹ * π = H⁻¹ * π) (Q u : FlipCondition n ℂ) :
    ((1 - π) * (H * Q) = 0 ∧ H * Q * u = π → (1 - p) * Q = 0 ∧ ∃ u, Q * u = p) ∧
      ((1 - p) * Q = 0 ∧ Q * u * p = p → (1 - π) * (H * Q) = 0 ∧ H * Q * (u * H⁻¹ * π) = π) := by
  have cn := fun A : FlipCondition n ℂ => nonsing_inv_mul_cancel_left H A d.isUnit
  simp only [sub_mul, one_mul, sub_eq_zero]
  refine ⟨fun ⟨z2Impl, powMemAddSubmonoid⟩ => ⟨?_, u * (H * p), (cn _).symm.trans ?_⟩, fun ⟨q1Impl, q2Impl⟩ => ⟨?_, ?_⟩⟩
  · have e : Q = H⁻¹ * π * (H * Q) := by rw [mul_assoc, ← z2Impl, cn]
    calc Q = H⁻¹ * π * (H * Q) := e
      _ = p * (H⁻¹ * π * (H * Q)) := by rw [← mul_assoc p, ← mul_assoc p, powBoundInProof_2]
      _ = p * Q := by rw [← e]
  · rw [show H * (Q * (u * (H * p))) = H * Q * u * H * p by simp only [mul_assoc], powMemAddSubmonoid, x2Impl, cn]
  · calc H * Q = H * p * Q := by rw [mul_assoc, ← q1Impl]
      _ = π * H * p * Q := by rw [x2Impl]
      _ = π * (H * Q) := by rw [mul_assoc, ← q1Impl, mul_assoc]
  · calc H * Q * (u * H⁻¹ * π) = H * Q * (u * (p * H⁻¹ * π)) := by rw [powBoundInProof_2, mul_assoc u]
      _ = H * (Q * u * p * H⁻¹ * π) := by simp only [mul_assoc]
      _ = π := by rw [q2Impl, powBoundInProof_2, mul_nonsing_inv_cancel_left _ _ d.isUnit]

theorem matrixGt_59 {ι κ μ : Type} (ν : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] {n : ℕ} {Ω : Set (ι → ℂ)}
    {x : (ι → ℂ) → κ → ℂ} {H : (ι → ℂ) → FlipCondition n ℂ} {submoduleExpIdentity_4 : μ → (ι → ℂ) → ι → ℂ} {a : μ → κ → MvPolynomial κ ℂ}
    {B : μ → FlipCondition n (MvPolynomial κ ℂ)} (op : IsOpen Ω)
    (on : ∀ z, (∀ f, (∀ v ∈ Ω, eval (x v) f = 0) → eval z f = 0) → ∃ v ∈ Ω, x v = z)
    (g : ∀ v ∈ Ω, (∀ o, AnalyticAt ℂ (fun v => x v o) v) ∧ (H v).det ≠ 0 ∧ (∀ p q, AnalyticAt ℂ (fun v => H v p q) v) ∧
      (∀ z, ∃ r : μ → ℂ, z = ∑ k, r k • submoduleExpIdentity_4 k v) ∧ ∀ k, AnalyticAt ℂ (submoduleExpIdentity_4 k) v ∧
        (∀ o, fderiv ℂ (fun v => x v o) v (submoduleExpIdentity_4 k v) = eval (x v) (a k o)) ∧
        ∀ p q, fderiv ℂ (fun v => H v p q) v (submoduleExpIdentity_4 k v) = ((B k).map (eval (x v)) * H v) p q) :
    ∃ a', IsOpenAnalyticOnNhdSpanCountableTo Ω (fun (l : ν → FlipCondition n ℂ) v => primrecGtUnpair_2 (x v) (H v) l) submoduleExpIdentity_4 a' := by
  have analyticAtGtPolynomial : ∀ l : ν → FlipCondition n ℂ, ∀ v ∈ Ω, ∀ i, AnalyticAt ℂ (fun v => primrecGtUnpair_2 (x v) (H v) l i) v := fun l v u => by
    rintro (o | p)
    exacts [(g v u).1 o, subringInProof_2.mul (g v u).2.2.1 (subringInProof_2.const _) _ _]
  refine ⟨fun k => Sum.elim (fun o => rename Sum.inl (a k o)) fun p => ∑ r, rename Sum.inl (B k p.2.1 r) * X (.inr (p.1, r, p.2.2)),
    op, ⟨fun l v u => analyticAt_pi_iff.2 (analyticAtGtPolynomial l v u), fun k v u => ((g v u).2.2.2.2 k).1⟩, fun v u => (g v u).2.2.2.1,
    fun l k v u => ?_, fun z u => ?_⟩
  · obtain ⟨-, -, x1, -, x2Impl⟩ := g v u
    rw [fderiv_pi fun i => (analyticAtGtPolynomial l v u i).differentiableAt]
    funext i
    rcases i with o | p
    · exact ((x2Impl k).2.1 o).trans (aevalEqEval _ _ _).symm
    · refine (DFunLike.congr_fun (HasFDerivAt.fun_sum (u := Finset.univ) fun r _ =>
        (x1 p.2.1 r).differentiableAt.hasFDerivAt.mul_const (l p.1 r p.2.2)).fderiv (submoduleExpIdentity_4 k v)).trans ?_
      simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, (x2Impl k).2.2, Sum.elim_inr,
        map_sum, map_mul, primrecGtUnpair_2, aevalEqEval, eval_X, mul_comm (l p.1 _ _)]
      exact congrFun (congrFun (Matrix.mul_assoc ((B k).map (eval (x v))) (H v) (l p.1)) p.2.1) p.2.2
  · obtain ⟨v, y1Impl, hRLeY⟩ := on (z ∘ Sum.inl) fun f y => (eval_rename Sum.inl z f).symm.trans (u (rename Sum.inl f)
      fun l v m => (aevalEqEval _ _ _).trans (y v m))
    refine ⟨fun a => (H v)⁻¹ * of fun p q => z (.inr (a, p, q)), v, y1Impl, funext ?_⟩
    rintro (o | p)
    exacts [congrFun hRLeY o, congrFun (congrFun (mul_nonsing_inv_cancel_left _ _ (g v y1Impl).2.1.isUnit) _) _]

set_option maxHeartbeats 800000 in
theorem aMemIntermediateField (k1Impl : SiegelModularVarieties.F.submoduleMatrix_9) (k2Impl : SiegelModularVarieties.F.ModelClosedConditionCondition_2) (kroneckerMapEqTrace : SiegelModularVarieties.F.ModelClosedConditionCondition) (n1 : SiegelModularVarieties.F.submoduleMatrix) (t1 : SiegelModularVarieties.ElimPolynomialCondition) : UniqCondition := by
  intro autExpIdentity subringInProof_26 idealIdentity sec analyticAtEqFderivGt metricBall rel submoduleSubmoduleIdentity_3 as alg lv mulVecLinArithmeticAction D M κ _ θ 𝒯 m0 maxLeMaxRightMap bs V hV
  classical
  obtain ⟨c, -⟩ := subringInProof_26 D
  obtain ⟨hN, kroneckerMapEqTrace⟩ := kroneckerMapEqTrace _ _ _ _ _ bs.model
  obtain ⟨i1Impl, i2Impl, i3Impl, i4Impl, powBoundInProof_12⟩ := n1 _ _ _ hN
  obtain ⟨s0, evalEqFderiv⟩ := submoduleSubmoduleIdentity_3 D M κ θ 𝒯 m0 maxLeMaxRightMap bs
  replace alg := alg D M κ θ 𝒯 m0 maxLeMaxRightMap bs
  choose 𝓡 mU r1 r2 using rel D M κ θ 𝒯 m0 maxLeMaxRightMap bs
  have mvPolynomialBound_2 : ∀ {Z}, SiegelModularVarieties.F.ClosedImpl D.X (isHomogeneousIdentity θ) Z → Z ⊆ D.X := fun ⟨_, _, e⟩ _ u => (e.subset u).1
  have valuationSubringValuation : ∀ {k} {P : MvPolynomial κ ℂ}, P.IsHomogeneous k → SiegelModularVarieties.F.ClosedImpl D.X (isHomogeneousIdentity θ) {y ∈ D.X | eval (θ y) P = 0} :=
    fun {k P} h => ⟨{fun y => eval (θ y) P}, singleton_subset_iff.2 ⟨k, P, h, fun _ => trivial, rfl⟩, by simp⟩
  have differentiableOnGtEval : ∀ {W S}, IsLeast {S | submoduleInProof_61 D M S ∧ W ⊆ S} S → SiegelModularVarieties.F.defect D.X (isHomogeneousIdentity θ) (submoduleInProof_61 D M) W =
      (SiegelModularVarieties.F.dim D.X (isHomogeneousIdentity θ) S : ℤ) - SiegelModularVarieties.F.dim D.X (isHomogeneousIdentity θ) W := fun {W S} h => congrArg (fun k : ℕ => (k : ℤ) - SiegelModularVarieties.F.dim D.X (isHomogeneousIdentity θ) W)
    (IsLeast.csInf_eq ⟨⟨S, h.1.1, h.1.2, rfl⟩, by rintro _ ⟨T, u, v, rfl⟩; exact i4Impl _ _ (h.2 ⟨u, v⟩)⟩)
  have dl : ∀ {W S}, submoduleInProof_61 D M S → W ⊆ S → SiegelModularVarieties.F.defect D.X (isHomogeneousIdentity θ) (submoduleInProof_61 D M) W ≤
      (SiegelModularVarieties.F.dim D.X (isHomogeneousIdentity θ) S : ℤ) - SiegelModularVarieties.F.dim D.X (isHomogeneousIdentity θ) W := fun {W S} u v =>
    sub_le_sub_right (Int.ofNat_le.2 (Nat.sInf_le (by exact ⟨S, u, v, rfl⟩))) _
  have hEquivPermEqPow_2 : ∀ {W S}, SiegelModularVarieties.F.Subvariety D.X (isHomogeneousIdentity θ) W → SiegelModularVarieties.F.Subvariety D.X (isHomogeneousIdentity θ) S → W ⊆ S →
      SiegelModularVarieties.F.dim D.X (isHomogeneousIdentity θ) S ≤ SiegelModularVarieties.F.dim D.X (isHomogeneousIdentity θ) W → W = S := fun {W S} u v x y =>
    by_contra fun n => ((powBoundInProof_12 W u).2 S v (x.ssubset_of_ne n)).not_ge y
  have : Countable (CoeffConstantZeroCondition D.n) := Function.Surjective.countable (f := fun s : Finset (MatrixMvPolynomialCondition D.n ℚ) => Submodule.span ℚ (s : Set (MatrixMvPolynomialCondition D.n ℚ)))
    fun U => IsNoetherian.noetherian U
  obtain ⟨en, residueEqZero_2⟩ := exists_surjective_nat (CoeffConstantZeroCondition D.n)
  by_contra con
  choose W hW using fun n => not_forall.1 fun u => con ⟨en '' Iic n, (finite_Iic n).image en, u⟩
  have op := fun n => (Classical.not_imp.1 (hW n)).1
  choose S hS using fun n => s0.2 _ (op n).1
  suffices ∃ U, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∃ y, D.SubSubmoduleCondition U y ∧ S n = fixedFieldMemIcc (D.subMembership M) (D.submoduleSubmodule U y) by
    obtain ⟨U, h⟩ := this
    obtain ⟨k, rfl⟩ := residueEqZero_2 U
    obtain ⟨n, ⟨y, u, v⟩, x⟩ := (h.and ((eventually_ge_atTop k).filter_mono Nat.hyperfilter_le_atTop)).exists
    exact hW n fun _ => ⟨_, ⟨k, x, rfl⟩, y, u, v ▸ hS n⟩
  generalize hyperfilter ℕ = 𝒰
  clear hW con
  obtain ⟨w, hw⟩ := filterEqX_2 𝒰 (fun n => SiegelModularVarieties.F.dim D.X (isHomogeneousIdentity θ) (W n)) (finite_Iic _) fun n => i4Impl _ _ (op n).2.1
  obtain ⟨m, hm⟩ := filterEqX_2 𝒰 (fun n => SiegelModularVarieties.F.dim D.X (isHomogeneousIdentity θ) (S n)) (finite_Iic _) fun n => i4Impl _ _ (mvPolynomialBound_2 (s0.1 _ (hS n).1.1).1)
  rcases w with _ | w
  · refine ⟨⊥, hw.mono fun n u => ?_⟩
    obtain ⟨y, hy⟩ := (op n).1.2.1
    have o := submoduleMemBot (mvPolynomialBound_2 (op n).1.1 hy)
    have e := hEquivPermEqPow_2 (alg ⊥ y o).1 (op n).1 (by
      rintro _ ⟨γ, g1, x, x1, rfl⟩
      obtain rfl : x = y := sub_eq_zero.1 (submoduleIdentity_3 LinearMap.id ⊥ (fun a v => by
        rw [(Submodule.mem_bot ℚ).1 v]; exact funext fun _ => Rat.cast_zero) x1.2)
      have valuationBound := aevalMemO (((lv D M).1 γ).1 g1).1 x1.1
      obtain ⟨r, -, e⟩ := (bs.sep x x1.1 _ valuationBound).2 ⟨γ, g1, rfl⟩
      obtain ⟨T, t1, t2⟩ := (op n).1.1
      refine t2.superset ⟨valuationBound, fun f v => ?_⟩
      have z := (t2.subset hy).2 f v
      obtain ⟨k, P, p1, -, rfl⟩ := t1 v
      exact (congrArg (eval · P) e).trans ((hom p1 _ _).trans (mul_eq_zero_of_right _ z))) (u.le.trans (Nat.zero_le _))
    exact ⟨y, o, ((hS n).2 ⟨⟨⊥, y, o, rfl⟩, e.superset⟩).antisymm (e.subset.trans (hS n).1.2)⟩
  obtain ⟨Z₁, z1Impl, z2Impl⟩ := hN.wf {Z | SiegelModularVarieties.F.ClosedImpl D.X (isHomogeneousIdentity θ) Z ∧ ∀ᶠ n in (𝒰 : Filter ℕ), W n ⊆ Z}
    ⟨V, hV.1, .of_forall fun n => (op n).2.1⟩ fun _ u => u.1
  obtain ⟨y₁, hy₁⟩ : Z₁.Nonempty := z1Impl.2.exists.elim fun n u => (op n).1.2.1.mono u
  obtain ⟨c₀, k, h, H, submoduleExpIdentity_4, a, B, g1, g2, continuousLinearMapInProof, subgroupInProof_2, decayLog⟩ := idealIdentity D M κ θ 𝒯 m0 maxLeMaxRightMap bs c y₁ (mvPolynomialBound_2 z1Impl.1 hy₁)
  have hh : ∀ᶠ n in (𝒰 : Filter ℕ), ¬ W n ⊆ {y ∈ D.X | eval (θ y) h = 0} := Ultrafilter.eventually_not.2 fun u =>
    g2 (z2Impl ⟨i1Impl _ _ z1Impl.1 (valuationSubringValuation g1), (z1Impl.2.and u).mono fun _ v => subset_inter v.1 v.2⟩ inter_subset_left hy₁).2.2
  have h0 : ∀ y ∈ D.X, eval (θ y) h ≠ 0 → θ y c₀ ≠ 0 := fun y u v => by
    have := decayLog _ (c.bij.2 y u).1
    rw [(c.bij.2 y u).2.1] at this
    exact (this v).1
  have idealMembership_2 : ∀ {Z}, SiegelModularVarieties.F.ClosedImpl D.X (isHomogeneousIdentity θ) Z → ∀ v ∈ c.Ω, c.pt v ∉ Z → ∀ᶠ v' in 𝓝 v, v' ∈ c.Ω ∧ c.pt v' ∉ Z :=
    fun ⟨T, t1, t2⟩ v u x => by
      obtain ⟨f, f1, f2⟩ : ∃ f ∈ T, f (c.pt v) ≠ 0 := by_contra fun n => x (t2.superset ⟨(c.bij.1 v u).1, fun f y =>
        by_contra fun z => n ⟨f, y, z⟩⟩)
      obtain ⟨k, P, -, -, rfl⟩ := t1 f1
      exact Eventually.and (c.op.1.mem_nhds u) (((analyticOnNhdGtMvPolynomial (γ := fun v => θ (c.pt v)) (fun i => continuousLinearMapInProof i v u) P).continuousAt.eventually_ne
        f2).mono fun v' y z => y ((t2.subset z).2 _ f1))
  let φ := fun (l : Option (Fin m) × Option (Fin m) → FlipCondition D.n ℂ) (v : Fin c.N → ℂ) => primrecGtUnpair_2 (polynomialInProof_15 θ c₀ h (c.pt v)) (H v) l
  obtain ⟨a', F⟩ : ∃ a', IsOpenAnalyticOnNhdSpanCountableTo {v ∈ c.Ω | eval (θ (c.pt v)) h ≠ 0} φ submoduleExpIdentity_4 a' := matrixGt_59 _ (a := a) (B := B)
    (isOpen_iff_mem_nhds.2 fun v u => (idealMembership_2 (valuationSubringValuation g1) v u.1 fun x => u.2 x.2).mono fun v' x =>
      ⟨x.1, fun y => x.2 ⟨(c.bij.1 _ x.1).1, y⟩⟩) (fun z u => by
      obtain ⟨y, y1Impl, y2, hRLeY⟩ := subgroupInProof_2 z fun f x => u f fun v m => x _ (c.bij.1 v m.1).1 m.2
      rw [← (c.bij.2 y y1Impl).2.1] at y2 hRLeY
      exact ⟨_, ⟨(c.bij.2 y y1Impl).1, y2⟩, hRLeY⟩) fun v u => by
    obtain ⟨x0, x1, x2Impl, -, -, powBoundInProof_2⟩ := decayLog v u.1 u.2
    have r := fun i => (continuousLinearMapInProof i v u.1).div (continuousLinearMapInProof c₀ v u.1) x0
    refine ⟨?_, x1, x2Impl, powBoundInProof_2⟩
    rintro (_ | i)
    · exact (analyticOnNhdGtMvPolynomial (γ := fun v => totalDegreeEqAeval θ c₀ (c.pt v)) r h).inv (show eval _ h ≠ 0 by
        rw [intermediateFieldIdentity_7, hom g1]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero x0)) u.2)
    · exact r i
  replace F := F.ext (ρ := Fin m ⊕ Fin D.n × Fin D.n)
  have valueEqZero_27 : ∃ y ∈ V, θ y c₀ ≠ 0 := hh.exists.elim fun n u => (not_subset.1 u).elim fun y v =>
    ⟨y, (op n).2.1 v.1, h0 y (mvPolynomialBound_2 (op n).1.1 v.1) fun x => v.2 ⟨mvPolynomialBound_2 (op n).1.1 v.1, x⟩⟩
  replace k2Impl := (k2Impl _ _ _ _ _ bs.model).2 c₀
  have rangeIff_2 : ∀ y ∈ D.X, θ y c₀ ≠ 0 → totalDegreeEqAeval θ c₀ y ∈ zeroLocus ℂ (existsDifferentiableOnMetric θ c₀ V) → y ∈ V := fun y u v x =>
    (k2Impl.1 V hV valueEqZero_27).2.1.subset ⟨u, fun Q q k e => (mul_eq_zero.1 ((hom e _ _).symm.trans ((congrArg (eval · Q)
      (intermediateFieldIdentity_7 θ c₀ y).symm).trans (x Q q)))).resolve_left (pow_ne_zero _ (inv_ne_zero v))⟩
  have zc : ∀ l (v : Fin c.N ⊕ Fin m ⊕ Fin D.n × Fin D.n → ℂ), v ∘ Sum.inl ∈ c.Ω → eval (θ (c.pt (v ∘ Sum.inl))) h ≠ 0 →
      Sum.elim (φ l (v ∘ Sum.inl)) (v ∘ Sum.inr) ∈ addSubgroupInProof_5 m (existsDifferentiableOnMetric θ c₀ V) (D.natDegreeNeEval_2 D.y₀) →
      c.pt (v ∘ Sum.inl) ∈ V ∧ CorollariesLogCotangentCarrier D (c.pt (v ∘ Sum.inl)) (fderivGt l fun i => v (.inr (.inl i))) := fun l v u x z => by
    obtain ⟨x0, x1, -, x2Impl, powBoundInProof_2, -⟩ := decayLog _ u x
    exact (elimIffZeroLocus.1 z).imp (rangeIff_2 _ (c.bij.1 _ u).1 x0) (valuationBound x1 x2Impl powBoundInProof_2 _ _).1
  have G : ∀ n, SiegelModularVarieties.F.dim D.X (isHomogeneousIdentity θ) (W n) = w + 1 ∧ SiegelModularVarieties.F.dim D.X (isHomogeneousIdentity θ) (S n) = m ∧
      ¬ W n ⊆ {y ∈ D.X | eval (θ y) h = 0} → ∃ (l : Option (Fin m) × Option (Fin m) → FlipCondition D.n ℂ) (j : Fin (w + 1) → κ)
      (s : (Fin (w + 1) → ℂ) → Fin c.N ⊕ Fin m ⊕ Fin D.n × Fin D.n → ℂ) (W' : Set (MatrixMvPolynomialCondition D.n ℝ)), SiegelModularVarieties.F.ClosedImpl D.X (isHomogeneousIdentity θ) W' ∧
      {y ∈ D.X | eval (θ y) h = 0} ⊆ W' ∧ (∀ y ∈ V, y ∉ W' → ∀ z, CorollariesLogCotangentCarrier D y (fderivGt l z) → y ∈ W n) ∧ AnalyticAt ℂ s 0 ∧
      ∀ᶠ τ in 𝓝 0, (s τ ∘ Sum.inl ∈ c.Ω ∧ c.pt (s τ ∘ Sum.inl) ∉ W') ∧
        Sum.elim (φ l (s τ ∘ Sum.inl)) (s τ ∘ Sum.inr) ∈ addSubgroupInProof_5 m (existsDifferentiableOnMetric θ c₀ V) (D.natDegreeNeEval_2 D.y₀) ∧
        ∀ i, totalDegreeEqAeval θ c₀ (c.pt (s τ ∘ Sum.inl)) (j i) = totalDegreeEqAeval θ c₀ (c.pt (s 0 ∘ Sum.inl)) (j i) + τ i := fun n ⟨e1, e2, e3Impl⟩ => by
    obtain ⟨⟨U, y, o, eSImpl⟩, sub⟩ := (hS n).1
    obtain ⟨f1, f2⟩ := i2Impl _ (i1Impl _ _ hV.1 (s0.1 _ (hS n).1.1).1)
    obtain ⟨f3Impl, f4⟩ := i3Impl _ ((f1.diff (t := {W n})).insert {y ∈ D.X | eval (θ y) h = 0}) (by
      rintro _ (rfl | u); exacts [valuationSubringValuation g1, u.1.1.1.1])
    have constantCoeffEqAdd := subset_sUnion_of_mem (mem_insert {y ∈ D.X | eval (θ y) h = 0}
      ({Y | Maximal (fun Y => SiegelModularVarieties.F.Subvariety D.X (isHomogeneousIdentity θ) Y ∧ Y ⊆ V ∩ S n) Y} \ {W n}))
    have sc := sec D M κ θ 𝒯 m0 maxLeMaxRightMap bs c (W n) _ c₀ U y (op n).1 f3Impl (fun u => by
      obtain ⟨Y, rfl | ⟨y1Impl, y2⟩, v⟩ := f4 _ (op n).1 u
      · exact e3Impl v
      have x := v.ssubset_of_ne (Ne.symm y2)
      have x1 := ((op n).2.2 Y y1Impl.1.1 x (y1Impl.1.2.trans inter_subset_left)).trans_le (dl (hS n).1.1 (y1Impl.1.2.trans inter_subset_right))
      have x2Impl := (powBoundInProof_12 _ (op n).1).2 Y y1Impl.1.1 x
      rw [differentiableOnGtEval (hS n)] at x1
      omega) (fun x u v => h0 x u fun z => v (constantCoeffEqAdd ⟨u, z⟩)) o (eSImpl ▸ sub)
    rw [e1] at sc
    obtain ⟨γ, gcdInProof_2, j, s, a1, a2, a3, a4Impl⟩ := sc
    obtain ⟨o', e4, e5, -⟩ := mulVecLinArithmeticAction D D _ U y ((lv D M).2 γ (((lv D M).1 γ).1 gcdInProof_2).1) o
    have ch := analyticAtEqFderivGt D c _ _ o'
    rw [e5, ← (alg U y o).2, ← eSImpl, e2, ← e4, matrixEqArithmeticAction] at ch
    obtain ⟨l, η, R, c1, c2⟩ := ch
    have ackBound_2 := a1.continuousAt.eventually (idealMembership_2 f3Impl _ a2 a3)
    have nz := fun v (u : v ∈ c.Ω) => mt fun z : eval (θ (c.pt v)) h = 0 => @constantCoeffEqAdd (c.pt v) ⟨(c.bij.1 v u).1, z⟩
    refine ⟨l, j, fun τ => Sum.elim (s τ) (Sum.elim (η (s τ)) fun p => (R (s τ) * (H (s τ))⁻¹ * D.natDegreeNeEval_2 D.y₀) p.1 p.2), _, f3Impl, constantCoeffEqAdd,
      fun x u v z q => ?_, analyticAt_pi_iff.2 ?_, (ackBound_2.and a4Impl).mono fun τ u => ⟨u.1, ?_, u.2.2⟩⟩
    · obtain ⟨x', q1Impl, rfl⟩ := c1 x (mvPolynomialBound_2 hV.1 u) z q
      obtain ⟨Y, y1Impl, y2⟩ := f2.subset ⟨u, eSImpl.superset ⟨γ, gcdInProof_2, x', q1Impl, rfl⟩⟩
      exact by_contra fun nn => v ⟨Y, Or.inr ⟨y1Impl, fun e => nn (e.subset y2)⟩, y2⟩
    · have x := decayLog _ a2 (nz _ a2 a3)
      rintro (i | i | p)
      exacts [analyticAt_pi_iff.1 a1 i, analyticAt_pi_iff.1 ((c2 _ a2).1.comp a1) i,
        (((subringInProof_2.mul (c2 _ a2).2.1 (subringInProof_2.fderivIdentity x.2.2.1 x.2.1)).mul (subringInProof_2.const _)) p.1 p.2).comp a1]
    obtain ⟨x0, x1, -, x2Impl, powBoundInProof_2, -⟩ := decayLog _ u.1.1 (nz _ u.1.1 u.1.2)
    exact elimIffZeroLocus.2 ⟨fun f v => v _ ⟨_, ⟨(op n).2.1 u.2.1.1, x0⟩, rfl⟩, (valuationBound x1 x2Impl powBoundInProof_2 _ _).2 ((c2 _ u.1.1).2.2 u.2.1.2)⟩
  have : Nonempty κ := ⟨c₀⟩
  choose! l j s W' submonoidInProof G2 MvPolynomialIdealCondition subgroupInProof_6 AddValuationCondition using G
  obtain ⟨j₀, hj⟩ := filterEqX_2 𝒰 j finite_univ fun _ => trivial
  obtain ⟨A, hA⟩ := evalIff_12 (existsDifferentiableOnMetric θ c₀ V : Set (MvPolynomial κ ℂ))
  have P := hw.and (hm.and hh)
  obtain ⟨l₀, β, t₀, b0Impl, b1Impl, b2Impl, b3Impl, b, b4Impl, pointSubmoduleLePow⟩ := zeroLocusEqEval autExpIdentity F (Sum.inl ∘ Sum.inl ∘ some) j₀ 𝒰 l s (evalIffAddSubgroup m (existsDifferentiableOnMetric θ c₀ V) (D.natDegreeNeEval_2 D.y₀))
    ((countable_iUnion fun U => (𝓡 U).countable_toSet).union (A.countable_toSet.image (rename Sum.inr)))
    ((P.and hj).mono fun n u => ⟨subgroupInProof_6 n u.1, ⟨(AddValuationCondition n u.1).self_of_nhds.1.1, fun z => (AddValuationCondition n u.1).self_of_nhds.1.2
      (G2 n u.1 ⟨(c.bij.1 _ (AddValuationCondition n u.1).self_of_nhds.1.1).1, z⟩)⟩, (AddValuationCondition n u.1).mono fun τ v => ⟨v.2.1, u.2 ▸ v.2.2⟩⟩)
  have hβ : SiegelModularVarieties.OpensDifferentiableAtToMulData β := differentiableOn_pi.1 b1Impl.differentiableOn
  have constantCoeffEqAlgebraMap : D.MetricBallCondition fun t => c.pt (β t ∘ Sum.inl) := ⟨fun i => (DifferentiableOn.fun_sum (u := Finset.univ) fun r _ =>
    (hβ (.inl r)).const_mul (c.B i r)).congr fun t u =>
      (congrFun (c.bij.2 _ (c.bij.1 _ (b3Impl t u).1.1).1).2.2 i).symm.trans (by rw [(c.bij.1 _ (b3Impl t u).1.1).2]; rfl),
    fun t u => (c.bij.1 _ (b3Impl t u).1.1).1, t₀, b0Impl, fun e => b2Impl (congrArg (totalDegreeEqAeval θ c₀) e)⟩
  have valueNeZero_6 := fun t u => (decayLog _ (b3Impl t u).1.1 (b3Impl t u).1.2).1
  obtain ⟨U, o, u1, primrecGtUnpair⟩ := as D M κ θ 𝒯 m0 maxLeMaxRightMap bs _ c₀ constantCoeffEqAlgebraMap valueNeZero_6
  have natDegreeEqEval : ∀ p : Fin D.n × Fin D.n, ∃ f : MvPolynomial (Fin m) ℂ, ∀ z, eval z f = fderivGt l₀ z p.1 p.2 := fun p =>
    ⟨∑ a : Option (Fin m) × Option (Fin m), a.1.elim 1 X * a.2.elim 1 X * C (l₀ a p.1 p.2), fun z => by
      simp only [fderivGt, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, eval_C]
      exact Finset.sum_congr rfl fun ⟨a, a'⟩ _ => by cases a <;> cases a' <;> simp⟩
  have hq : SiegelModularVarieties.OpensDifferentiableAtToMulData (SiegelModularVarieties.existsNeZeroInjective fun t => fderivGt l₀ fun i => β t (.inr (.inl i))) := fun p => (natDegreeEqEval p).elim fun f e =>
    DifferentiableOn.congr (fun t u => (analyticOnNhdGtMvPolynomial (γ := fun t i => β t (.inr (.inl i)))
      (fun i => analyticAt_pi_iff.1 (b1Impl t u) _) f).differentiableAt.differentiableWithinAt) fun t _ => (e _).symm
  have elimBound_4 := primrecGtUnpair _ b (metricBall D _ _ _ constantCoeffEqAlgebraMap hq (fun t u => (zc l₀ _ (b3Impl t u).1.1 (b3Impl t u).1.2 (b3Impl t u).2).2)
    ((t1 _ _ _ (fun t i => β t (.inr (.inl i))) _ (fun i => hβ _) hq (cardBound_26 _)).2 fun p => (natDegreeEqEval p).elim fun f e =>
      ⟨Polynomial.X - Polynomial.C f, ⟨0, Metric.mem_ball_self one_pos, ((Polynomial.monic_X_sub_C f).map _).ne_zero⟩,
        fun t _ => by simp [e, SiegelModularVarieties.existsNeZeroInjective]⟩)) b4Impl
  rw [Fintype.card_fin, r1 U _ o] at elimBound_4
  have z0 := Metric.mem_ball_self (x := (0 : ℂ)) one_pos
  have addBound : ∀ p ∈ D.X, ∀ q ∈ D.X, θ p c₀ ≠ 0 → θ q c₀ ≠ 0 → ((∀ f ∈ 𝓡 U, eval (Sum.elim (totalDegreeEqAeval θ c₀ p) (totalDegreeEqAeval θ c₀ q)) f = 0) ↔
      ∃ y, D.SubSubmoduleCondition U y ∧ p ∈ fixedFieldMemIcc (D.subMembership M) {y} ∧ q ∈ fixedFieldMemIcc (D.subMembership M) (D.submoduleSubmodule U y)) :=
    fun p u q v x y => by rw [intermediateFieldIdentity_7, intermediateFieldIdentity_7]; exact r2 U p u q v _ _ (inv_ne_zero x) (inv_ne_zero y)
  refine ⟨U, (P.and pointSubmoduleLePow).mono fun n u => ?_⟩
  obtain ⟨τ, ⟨Y, y1Impl, y2, hRLeY⟩, v⟩ := (u.2.and_eventually (AddValuationCondition n u.1)).exists
  have pXImpl := (c.bij.1 _ v.1.1).1
  have hZeroLocusEqEvalIdentity : ∀ q ∈ Y, q ∈ zeroLocus ℂ (existsDifferentiableOnMetric θ c₀ V) := fun q x => (hA q).1 fun f y => (evalIdentity_48 _ q f).symm.trans
    ((y2 q x).1 _ (Or.inr ⟨f, y, rfl⟩) ((evalIdentity_48 _ _ f).trans ((hA _).2 (b3Impl t₀ b0Impl).2.1 f y)))
  have submoduleInProof_24 : ∃ y ∈ W n, θ y c₀ ≠ 0 := (not_subset.1 u.1.2.2).imp fun y v =>
    ⟨v.1, h0 y (mvPolynomialBound_2 (op n).1.1 v.1) fun x => v.2 ⟨mvPolynomialBound_2 (op n).1.1 v.1, x⟩⟩
  have hInrIdentity_12 : vanishingIdeal ℂ Y ≤ existsDifferentiableOnMetric θ c₀ (W n) := by_contra fun nn => by
    obtain ⟨g, g0Impl, idealIdentity⟩ := gNeRename k1Impl (k2Impl.1 _ (op n).1 submoduleInProof_24).1 (left_lt_sup.2 nn) ((kroneckerMapEqTrace _ c₀ (op n).1 submoduleInProof_24).symm.trans u.1.1).le j₀
    refine g0Impl (hRLeY _ ((continuous_pi fun i => continuous_apply (Sum.inl i)).continuousAt.eventually
      (idealMembership_2 (submonoidInProof n u.1) _ v.1.1 v.1.2)) g fun x oneMemPow powBoundInProof oneBound => (eval_rename j₀ (totalDegreeEqAeval θ c₀ (c.pt (x ∘ Sum.inl))) g).symm.trans ?_)
    have nz : eval (θ (c.pt (x ∘ Sum.inl))) h ≠ 0 := fun z => oneMemPow.2 (G2 n u.1 ⟨(c.bij.1 _ oneMemPow.1).1, z⟩)
    have z := zc _ x oneMemPow.1 nz powBoundInProof
    exact (show existsDifferentiableOnMetric θ c₀ (W n) ⊔ vanishingIdeal ℂ Y ≤ RingHom.ker (eval (totalDegreeEqAeval θ c₀ (c.pt (x ∘ Sum.inl)))) from sup_le
      (fun f y => y _ ⟨_, ⟨MvPolynomialIdealCondition n u.1 _ z.1 oneMemPow.2 _ z.2, (decayLog _ oneMemPow.1 nz).1⟩, rfl⟩) fun f y => y _ oneBound) idealIdentity
  generalize hp : c.pt (s n τ ∘ Sum.inl) = p at pXImpl
  let 𝒞 := ⋃ y ∈ {y | D.SubSubmoduleCondition U y ∧ p ∈ fixedFieldMemIcc (D.subMembership M) {y}},
    {Y | Maximal (fun Y => SiegelModularVarieties.F.Subvariety D.X (isHomogeneousIdentity θ) Y ∧ Y ⊆ V ∩ fixedFieldMemIcc (D.subMembership M) (D.submoduleSubmodule U y)) Y}
  have : Countable (FlipCondition D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (memPts D.n) := Units.val_injective.countable
  have mvPolynomialBound : 𝒞.Countable := Countable.biUnion ((countable_range fun γ : memPts D.n => arithmeticAction γ p).mono fun y ⟨_, γ, _, _, e, e'⟩ =>
    mem_range.2 ⟨γ⁻¹, by rw [e', e]; exact (arithmeticActionIdentity _ _ _).symm.trans (by rw [inv_mul_cancel, arithmeticActionEqEval])⟩)
    fun y x => (i2Impl _ (i1Impl _ _ hV.1 (alg U y x.1).1.1)).1.countable
  have comapIffValuation : ∀ E, SiegelModularVarieties.F.Subvariety D.X (isHomogeneousIdentity θ) E → (∃ y ∈ E, θ y c₀ ≠ 0) → ∀ 𝒟 ⊆ 𝒞, (∀ y ∈ E, θ y c₀ ≠ 0 → y ∈ ⋃₀ 𝒟) →
      ∃ C ∈ 𝒟, E ⊆ C := fun E e1 ⟨y, e2, e3Impl⟩ 𝒟 e4 e5 => by
    obtain ⟨C, rfl | x, x'⟩ := evalEqFderiv E _ e1 ((mvPolynomialBound.mono e4).insert {y ∈ D.X | eval (θ y) (X c₀) = 0}) (by
      rintro _ (rfl | x)
      exacts [valuationSubringValuation (isHomogeneous_X ℂ c₀), (mem_iUnion₂.1 (e4 x)).elim fun _ z => z.2.1.1.1]) fun y x => by
        rw [sUnion_insert]
        exact or_iff_not_imp_left.2 fun z => e5 y x fun z' => z ⟨mvPolynomialBound_2 e1.1 x, (eval_X _).trans z'⟩
    exacts [absurd ((eval_X _).symm.trans (x' e2).2) e3Impl, ⟨C, x, x'⟩]
  obtain ⟨C, ⟨c1, c2⟩, c3Impl⟩ := comapIffValuation _ (op n).1 submoduleInProof_24 {C ∈ 𝒞 | b + w ≤ SiegelModularVarieties.F.dim D.X (isHomogeneousIdentity θ) C} (sep_subset _ _) fun x x1 x2Impl => by
    have minInProof := mvPolynomialBound_2 (op n).1.1 x1
    obtain ⟨Q, q1Impl, q2Impl, q3Impl, q4Impl⟩ := (y2 (totalDegreeEqAeval θ c₀ x) (y1Impl.subset fun f y => hInrIdentity_12 y _ ⟨x, ⟨x1, x2Impl⟩, rfl⟩)).2
    obtain ⟨e1, e2⟩ := (k2Impl.2 Q ((show existsDifferentiableOnMetric θ c₀ D.X ≤ existsDifferentiableOnMetric θ c₀ V from vanishingIdeal_anti_mono (image_mono fun _ z =>
      ⟨mvPolynomialBound_2 hV.1 z.1, z.2⟩)).trans (le_trans (b := vanishingIdeal ℂ (zeroLocus ℂ Q)) (fun f y z z' => hZeroLocusEqEvalIdentity z (q4Impl z') f y) (IsPrime.vanishingIdeal_zeroLocus (K := ℂ) Q).le))).2 q1Impl
      ((bs.model.aevalIdentity_3 x minInProof).imp fun T t => ⟨t.1, fun y => t.2 (by
        simpa [totalDegreeEqAeval, Finset.prod_eq_zero_iff, x2Impl] using q3Impl _ y)⟩)
    have algebraMapInl_3 : x ∈ aevalIdentity_26 D.X θ Q := ⟨minInProof, fun f y k e => (mul_eq_zero.1 ((hom e _ _).symm.trans ((congrArg (eval · f)
      (intermediateFieldIdentity_7 θ c₀ x).symm).trans (q3Impl f y)))).resolve_left (pow_ne_zero _ (inv_ne_zero x2Impl))⟩
    obtain ⟨C, c1, c2⟩ := comapIffValuation _ e1 ⟨x, algebraMapInl_3, x2Impl⟩ 𝒞 subset_rfl fun q z1Impl z2Impl => by
      have divisorsImageInr := q4Impl (a := totalDegreeEqAeval θ c₀ q) fun f y => e2.ge y _ ⟨q, ⟨z1Impl, z2Impl⟩, rfl⟩
      obtain ⟨y, oneMemPow, powBoundInProof, oneBound⟩ := (addBound p pXImpl q z1Impl.1 (hp ▸ h0 _ (hp ▸ pXImpl) fun z => v.1.2 (G2 n u.1 ⟨hp ▸ pXImpl, z⟩)) z2Impl).1 fun f y =>
        hp ▸ (y2 _ divisorsImageInr).1 f (Or.inl (mem_iUnion.2 ⟨U, y⟩)) ((addBound _ (constantCoeffEqAlgebraMap.2.1 0 z0) _ (constantCoeffEqAlgebraMap.2.1 t₀ b0Impl) (valueNeZero_6 0 z0) (valueNeZero_6 t₀ b0Impl)).2
          ⟨_, o, xInclusion _ _ rfl, xInclusion _ _ (u1 t₀ b0Impl)⟩ f y)
      obtain ⟨C, c1, c2⟩ := (i2Impl _ (i1Impl _ _ hV.1 (alg U y oneMemPow).1.1)).2.subset ⟨rangeIff_2 q z1Impl.1 z2Impl (hZeroLocusEqEvalIdentity _ divisorsImageInr), oneBound⟩
      exact ⟨C, mem_iUnion₂.2 ⟨y, ⟨oneMemPow, powBoundInProof⟩, c1⟩, c2⟩
    exact ⟨C, ⟨c1, (q2Impl.trans ((kroneckerMapEqTrace _ c₀ e1 ⟨x, algebraMapInl_3, x2Impl⟩).trans (congrArg _ e2)).ge).trans (i4Impl _ _ c2)⟩, c2 algebraMapInl_3⟩
  obtain ⟨y, ⟨oneMemPow, -⟩, ofNatCond⟩ := mem_iUnion₂.1 c1
  have d1 := dl ⟨U, y, oneMemPow, rfl⟩ (ofNatCond.1.2.trans inter_subset_right)
  have d2 := ((alg U y oneMemPow).2.trans (r1 U y oneMemPow))
  have d3 := u.1.1
  have mulLePow := u.1.2.1
  obtain rfl : W n = C := by_contra fun nn => by
    have := (op n).2.2 C ofNatCond.1.1 (c3Impl.ssubset_of_ne nn) (ofNatCond.1.2.trans inter_subset_left)
    rw [differentiableOnGtEval (hS n)] at this
    omega
  exact ⟨y, oneMemPow, hEquivPermEqPow_2 (s0.1 _ (hS n).1.1) (alg U y oneMemPow).1 ((hS n).2 ⟨⟨U, y, oneMemPow, rfl⟩, ofNatCond.1.2.trans inter_subset_right⟩) (by omega)⟩

end PureShimura.G
