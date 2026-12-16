import P.ShafarevichVarieties.HolomorphicMaps.MvPolynomialIffHyperfilter

set_option autoImplicit false

noncomputable section

open Filter Topology MeasureTheory UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder

namespace ProjectiveVarieties.Hodge
namespace hMap_63
variable {n : ℕ}

theorem fderivIdentity_3 {f g : E n → ℂ} {y : E n} (a : ℂ) (p : DifferentiableAt ℝ f y) (q : DifferentiableAt ℝ g y) :
    fderiv ℝ (fun z => f z + a • g z) y = fderiv ℝ f y + a • fderiv ℝ g y :=
  (p.hasFDerivAt.add (q.hasFDerivAt.const_smul a)).fderiv

theorem addGt_190 {g g' : E n → FlipCondition n} {θ θ' : E n → Fin n → ℂ} {y₀ : E n} (a : ℂ) (p : ContDiffAtCondition g θ y₀) (q : ContDiffAtCondition g' θ' y₀) :
    ContDiffAtCondition (fun y => g y + a • g' y) (fun y => θ y + a • θ' y) y₀ := by
  unfold ContDiffAtCondition at p q ⊢
  filter_upwards [p, q] with y p q
  have d : ∀ j, DifferentiableAt ℝ (fun z => θ z j) y := fun j =>
    differentiableAt_pi.1 (p.1.differentiableAt (by simp)) j
  have d' : ∀ j, DifferentiableAt ℝ (fun z => θ' z j) y := fun j =>
    differentiableAt_pi.1 (q.1.differentiableAt (by simp)) j
  have e : ∀ j, fderiv ℝ (fun z => (θ z + a • θ' z) j) y = fderiv ℝ (fun z => θ z j) y + a • fderiv ℝ (fun z => θ' z j) y :=
    fun j => fderivIdentity_3 a (d j) (d' j)
  refine ⟨p.1.add (q.1.const_smul a), fun j k => ?_⟩
  obtain ⟨p1, p2⟩ := p.2 j k
  obtain ⟨q1Impl, q2Impl⟩ := q.2 j k
  unfold isPullbackSpec at p1 q1Impl ⊢
  unfold primrecGtEncode at p2 q2Impl ⊢
  rw [e j, e k]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Matrix.add_apply,
    Matrix.smul_apply] at p1 p2 q1Impl q2Impl ⊢
  exact ⟨by linear_combination p1 + a * q1Impl, by linear_combination p2 + a * q2Impl⟩

theorem eventuallyOfForallGt_3 (y₀ : E n) : ContDiffAtCondition (fun _ => (0 : FlipCondition n)) (fun _ => 0) y₀ :=
  Eventually.of_forall fun y => ⟨contDiffAt_const, fun j k => by simp [isPullbackSpec, primrecGtEncode]⟩

theorem addIdentity_900 {Z : submonoidInProof_2 n} (g g' : Z.M → FlipCondition n) (a : ℂ) (c : EtaleCoordinates n Z.M) :
    pullToP (fun x => g x + a • g' x) c = fun y => pullToP g c y + a • pullToP g' c y := by
  funext y
  simp only [pullToP, pull, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem repEqZero_2 {Z : submonoidInProof_2 n} (c : EtaleCoordinates n Z.M) : pullToP (fun _ => (0 : FlipCondition n)) c = fun _ => 0 := by
  funext y
  simp only [pullToP, pull, Matrix.mul_zero, Matrix.zero_mul]

variable {Z₀ Z : submonoidInProof_2 n}

def T (Φ : Z₀.M ≃ₜ Z.M) (x : Z₀.M) (c₀ : EtaleCoordinates n Z₀.M) (c : EtaleCoordinates n Z.M) (g₀ : Z₀.M → FlipCondition n) (g : Z.M → FlipCondition n)
    (η : Z₀.M → E n →L[ℝ] ℂ) : Prop :=
  ∃ (realInProof_3 θ : E n → Fin n → ℂ) (ψ : E n → ℂ), ContDiffAtCondition (pullToP g₀ c₀) realInProof_3 (c₀ x) ∧ ContDiffAtCondition (pullToP g c) θ (c (Φ x)) ∧
    ∀ᶠ y in 𝓝 (c₀ x), ContDiffAt ℝ ∞ ψ y ∧ toPEtaleCoordinates η c₀ y =
      ∑ j, θ (c (Φ (c₀.symm y))) j • (totalDegreeEqElim j ∘L algebraicIndependentEqZero c₀ (pNeNatDegree_2 Φ c) y) - ∑ j, realInProof_3 y j • totalDegreeEqElim j + fderiv ℝ ψ y

variable {Φ : Z₀.M ≃ₜ Z.M} {x : Z₀.M} {c₀ : EtaleCoordinates n Z₀.M} {c : EtaleCoordinates n Z.M}

theorem addGt_145 {g₀ g₀' : Z₀.M → FlipCondition n} {g g' : Z.M → FlipCondition n} {η η' : Z₀.M → E n →L[ℝ] ℂ} (a : ℂ) (p : T Φ x c₀ c g₀ g η)
    (q : T Φ x c₀ c g₀' g' η') :
    T Φ x c₀ c (fun x => g₀ x + a • g₀' x) (fun x => g x + a • g' x) (fun x => η x + a • η' x) := by
  obtain ⟨realInProof_3, θ, ψ, p1, p2, p3Impl⟩ := p
  obtain ⟨hPosSemidef, θ', ψ', q1Impl, q2Impl, q3Impl⟩ := q
  refine ⟨fun y => realInProof_3 y + a • hPosSemidef y, fun y => θ y + a • θ' y, fun y => ψ y + a • ψ' y, ?_, ?_, ?_⟩
  · rw [addIdentity_900]; exact addGt_190 a p1 q1Impl
  · rw [addIdentity_900]; exact addGt_190 a p2 q2Impl
  filter_upwards [p3Impl, q3Impl] with y p q
  refine ⟨p.1.add (q.1.const_smul a), ?_⟩
  have e : toPEtaleCoordinates (fun x => η x + a • η' x) c₀ y = toPEtaleCoordinates η c₀ y + a • toPEtaleCoordinates η' c₀ y := rfl
  rw [e, p.2, q.2, fderivIdentity_3 a (p.1.differentiableAt (by simp)) (q.1.differentiableAt (by simp))]
  simp only [Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib, smul_add, smul_sub, Finset.smul_sum,
    smul_assoc]
  abel

theorem minIdentity : T Φ x c₀ c (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, ?_, ?_, Eventually.of_forall fun y => ⟨contDiffAt_const, ?_⟩⟩
  · rw [repEqZero_2]; exact eventuallyOfForallGt_3 _
  · rw [repEqZero_2]; exact eventuallyOfForallGt_3 _
  · simp [toPEtaleCoordinates]

theorem sumGt_69 {ι : Type} (s : Finset ι) {g₀ : ι → Z₀.M → FlipCondition n} {g : ι → Z.M → FlipCondition n} {η : ι → Z₀.M → E n →L[ℝ] ℂ}
    (h : ∀ i, T Φ x c₀ c (g₀ i) (g i) (η i)) :
    T Φ x c₀ c (fun x => ∑ i ∈ s, g₀ i x) (fun x => ∑ i ∈ s, g i x) (fun x => ∑ i ∈ s, η i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using minIdentity
  | insert i s hi ih => simpa only [Finset.sum_insert hi, one_smul] using addGt_145 1 (h i) ih

theorem pderivEqTotalDegree {A B : FlipCondition n} {ε : ℝ} (hA : A.PosSemidef) (hB : B.PosDef) (e : 0 < ε) : (A + (ε : ℂ) • B).PosDef :=
  Matrix.PosDef.posSemidef_add hA (hB.smul (by exact_mod_cast e))

theorem pullPosSemidef {ι : Type} (s : Finset ι) {A : ι → FlipCondition n} (h : ∀ i, (A i).PosSemidef) : (∑ i ∈ s, A i).PosSemidef :=
  Finset.sum_induction A _ (fun _ _ a b => a.add b) Matrix.PosSemidef.zero fun i _ => h i

end hMap_63

open hMap_63 in
theorem zModKeyMap : BinaryPolynomialSourceConditionSub → RealUnivCondition → ModelContinuousCondition → SubmonoidEtaleCoordinatesCondition_2 → PosSemidefDetCondition := by
  intro h pMemIdeal zMod_10 supportEqUpdate n V _ _ _ G Z K Z₀ K₀ Φ hΦ hs r γ₀ γ hγ
  obtain ⟨η, hη⟩ := hs
  choose ξ hξ using fun i => (hγ i).1
  have key : ∀ x, ∃ (c₀ : EtaleCoordinates n Z₀.M) (c : EtaleCoordinates n Z.M), SourceChartAtCondition c₀ ∧ SourceChartAtCondition c ∧ x ∈ c₀.source ∧ Φ x ∈ c.source ∧
      T Φ x c₀ c (fun x => ∑ i, γ₀ i x) (fun x => ∑ i, γ i x) (fun x => ∑ i, ξ i x) ∧ T Φ x c₀ c Z₀.g Z.g η := fun x => by
    obtain ⟨c₀, c, realInProof_3, θ, ψ, a1, a2, a3, a4Impl, ackBound_2⟩ := hη x
    exact ⟨c₀, c, a1, a2, a3, a4Impl, sumGt_69 _ fun i => hξ i x c₀ c a1 a2 a3 a4Impl, realInProof_3, θ, ψ, ackBound_2⟩
  have cont : ∀ {g : E n → FlipCondition n} {θ y}, ContDiffAtCondition g θ y → ContinuousAt g y := fun p =>
    continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => (((h.E8 n V G).1 _ _ _ p).self_of_nhds.1 j k).continuousAt
  have d₀ := supportEqUpdate n Z₀ (fun x => ∑ i, γ₀ i x) fun x => by
    obtain ⟨c₀, c, a1, -, a3, -, ⟨realInProof_3, θ, ψ, p, -⟩, -⟩ := key x
    exact ⟨c₀, a1, a3, cont p⟩
  have d := supportEqUpdate n Z (fun x => ∑ i, γ i x) fun z => by
    obtain ⟨x, rfl⟩ := Φ.surjective z
    obtain ⟨c₀, c, -, a2, -, a4Impl, ⟨realInProof_3, θ, ψ, -, p, -⟩, -⟩ := key x
    exact ⟨c, a2, a4Impl, cont p⟩
  haveI := K.integralIdentity.1
  haveI := K₀.integralIdentity.1
  have l₀ := hMap_32.mvPolynomialIffHyperfilter K₀.μ d₀
  have l := hMap_32.mvPolynomialIffHyperfilter K.μ d
  simp only [Complex.ofReal_zero, zero_smul, add_zero] at l₀ l
  refine tendsto_nhds_unique_of_eventuallyEq l₀ l (eventually_mem_nhdsWithin.mono fun ε hε => ?_)
  have e0 : 0 < ε := hε
  have k₀ : PosDefSourceCondition Z₀ fun x => ∑ i, γ₀ i x + (ε : ℂ) • Z₀.g x :=
    ⟨fun x => pderivEqTotalDegree (pullPosSemidef _ fun i => (hγ i).2.1 x) (Z₀.pos x) e0, fun x => by
      obtain ⟨c₀, c, a1, -, a3, -, p, q⟩ := key x
      obtain ⟨realInProof_3, θ, ψ, p, -⟩ := addGt_145 (ε : ℂ) p q
      exact ⟨c₀, realInProof_3, a1, a3, p⟩⟩
  have k : PosDefSourceCondition Z fun x => ∑ i, γ i x + (ε : ℂ) • Z.g x :=
    ⟨fun x => pderivEqTotalDegree (pullPosSemidef _ fun i => (hγ i).2.2 x) (Z.pos x) e0, fun z => by
      obtain ⟨x, rfl⟩ := Φ.surjective z
      obtain ⟨c₀, c, -, a2, -, a4Impl, p, q⟩ := key x
      obtain ⟨realInProof_3, θ, ψ, -, p, -⟩ := addGt_145 (ε : ℂ) p q
      exact ⟨c, θ, a2, a4Impl, p⟩⟩
  obtain ⟨naturalInProof_56⟩ := (h.IdealMvPolynomialCondition_5 n V G (Z₀.existsEncArr _ k₀)).1
  obtain ⟨K'⟩ := (h.IdealMvPolynomialCondition_5 n V G (Z.existsEncArr _ k)).1
  have v := pMemIdeal n V G (Z.existsEncArr _ k) K' (Z₀.existsEncArr _ k₀) naturalInProof_56 Φ hΦ ⟨fun x => ∑ i, ξ i x + (ε : ℂ) • η x, fun x => by
    obtain ⟨c₀, c, a1, a2, a3, a4Impl, p, q⟩ := key x
    obtain ⟨realInProof_3, θ, ψ, p⟩ := addGt_145 (ε : ℂ) p q
    exact ⟨c₀, c, realInProof_3, θ, ψ, a1, a2, a3, a4Impl, p⟩⟩
  have r₀ := (zMod_10 n V G Z₀ K₀ _ k₀ naturalInProof_56).1 (fun _ => 1) continuous_const
  have r₁ := (zMod_10 n V G Z K _ k K').1 (fun _ => 1) continuous_const
  simp only [integral_const, smul_eq_mul, mul_one, one_mul] at r₀ r₁
  exact r₀.symm.trans (v.trans r₁)

end ProjectiveVarieties.Hodge
