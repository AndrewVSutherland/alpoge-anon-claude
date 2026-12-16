import P.MilnorWoodMethod.RootMonodromy.BirationalData

noncomputable section

open Set Filter Topology

namespace Arithmetic.MilnorWood.RootMonodromy
open Arithmetic.MilnorWood.Order TranspositionSystems

private lemma isClopenInProof {X : Type} [TopologicalSpace X] {s : Set X}
    (h : ∀ x, ∀ᶠ y in 𝓝 x, (y ∈ s ↔ x ∈ s)) : IsClopen s := by
  refine ⟨?_, ?_⟩
  · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    filter_upwards [h x] with y hy
    exact fun hysImpl => hx (hy.1 hysImpl)
  · rw [isOpen_iff_mem_nhds]
    intro x hx
    filter_upwards [h x] with y hy
    exact hy.2 hx

section NullCondition

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

private lemma nullCondition_9 (hC : PrimeDepCondition_2) (ε : Fin (d + 2) → Sym2 V) : NullCondition 1 ε ε :=
  (hC _ _ ε).1

private lemma NullCondition.inv' (hC : PrimeDepCondition_2) {ε ε' : Fin (d + 2) → Sym2 V} {φ : MulAut (Order.DualNumberInProof (d + 2))}
    (h : NullCondition φ ε ε') : NullCondition φ⁻¹ ε' ε :=
  ((hC _ _ ε).2.1 φ ε' h).1

private lemma NullCondition.trans' (hC : PrimeDepCondition_2) {ε ε' ε'' : Fin (d + 2) → Sym2 V}
    {φ ψ : MulAut (Order.DualNumberInProof (d + 2))} (h : NullCondition φ ε ε') (h' : NullCondition ψ ε' ε'') :
    NullCondition (ψ * φ) ε ε'' :=
  ((hC _ _ ε).2.1 φ ε' h).2.1 ψ ε'' h'

end NullCondition

variable {k d : ℕ}

private lemma continuousValuationCondition : Continuous (ValuationCondition.aevalIdentity_17 : ValuationCondition k d → SubmoduleColIdentityCondition d) :=
  ((continuous_snd.comp continuous_subtype_val).subtype_mk _)

private def valuationCondition_11 (Q : SchemeBranchSmoothCurveIntegralData k d) (u : ValuationCondition k d) : Set (ValuationCondition k d) := {x | ∃ β, NullCondition β (Q.ε x) (Q.ε u)}

private lemma nullConditionAll (hE : NullConditionAevalIdentityCondition) (Q : SchemeBranchSmoothCurveIntegralData k (d + 2)) (x : ValuationCondition k (d + 2)) :
    ∀ᶠ y in 𝓝 x, NullCondition (Q.R.K x.aevalIdentity_17 y.aevalIdentity_17) (Q.ε x) (Q.ε y) :=
  (hE k d Q).1 x

private lemma isClopenValuationCondition (hC : PrimeDepCondition_2) (hE : NullConditionAevalIdentityCondition) (Q : SchemeBranchSmoothCurveIntegralData k (d + 2)) (u : ValuationCondition k (d + 2)) :
    IsClopen (valuationCondition_11 Q u) := by
  refine isClopenInProof fun x => ?_
  filter_upwards [nullConditionAll hE Q x] with y hy
  simp only [valuationCondition_11, mem_ofPred_eq]
  constructor
  · rintro ⟨β, hβ⟩
    exact ⟨β * Q.R.K x.aevalIdentity_17 y.aevalIdentity_17, NullCondition.trans' hC hy hβ⟩
  · rintro ⟨β, hβ⟩
    exact ⟨β * (Q.R.K x.aevalIdentity_17 y.aevalIdentity_17)⁻¹, NullCondition.trans' hC (NullCondition.inv' hC hy) hβ⟩

private lemma notClosedUniv (hW : ForAllDataGenCondition) (hF : IsDiagCardCondition) (Q : SchemeBranchSmoothCurveIntegralData k (d + 2)) (u : ValuationCondition k (d + 2)) (v : Fin k) :
    ¬ClosedImpl (Q.ε u) .univ v := by
  intro hvImpl
  have hEdgesIdentity : IsDiagUnivCondition (Q.ε u) := (Q.edges u).1
  have hallImpl : ∀ w, ClosedImpl (Q.ε u) .univ w := by
    intro w
    obtain ⟨m, hm⟩ := hEdgesIdentity.2 v w
    obtain ⟨n, hn, hn1⟩ := hvImpl
    refine ⟨n, hn, ?_⟩
    have L := hW d (Fin k) (Q.ε u) v
    have hVIdentity : subalgebraMatrixInl (Q.ε u) v (cardLeAdd .univ ^ n) = v := by
      rw [← (L.2.2.2.2 (cardLeAdd .univ ^ n)).2.1, hn1, L.2.1]
    have e1 := ((L.2.2.2.2 (cardLeAdd .univ ^ n)).1 (cardLeAdd .univ ^ m)).2
    have e2 := ((L.2.2.2.2 (cardLeAdd .univ ^ m)).1 (cardLeAdd .univ ^ n)).2
    rw [hVIdentity, hn1, one_mul] at e1
    rw [hm, ← pow_mul_comm, e1] at e2
    exact (mul_eq_left.mp e2.symm)
  have h := (hF d (Fin k) (Q.ε u) .univ hEdgesIdentity.1).2 hallImpl
  have hc : 0 < cardQuotInProof_2 (Q.ε u) (Finset.univ : Finset (Fin (d + 2))) := by
    unfold cardQuotInProof_2
    have : Nonempty (Quot fun v w => subalgebraMatrixInl (Q.ε u) v (cardLeAdd (Finset.univ : Finset (Fin (d + 2)))) = w) :=
      ⟨Quot.mk _ ⟨0, Q.pos⟩⟩
    exact Nat.card_pos
  have hk := Q.genusImpl
  simp only [Finset.card_univ, Fintype.card_fin] at h
  omega

private def valuationConditionAevalIdentity_2 (Q : SchemeBranchSmoothCurveIntegralData k d) (u : ValuationCondition k d) (v : Fin k) (P : GrpSubgroupResidualIsDiagData (Q.ε u) v) (x y : ValuationCondition k d) : P.G :=
  open Classical in
  if x ∈ valuationCondition_11 Q u ∧ y ∈ valuationCondition_11 Q u then P.κ (Q.ε x) (Q.R.K x.aevalIdentity_17 y.aevalIdentity_17) (Q.ε y) else 1

private lemma cocycleUnfold (hC : PrimeDepCondition_2) (hE : NullConditionAevalIdentityCondition) (Q : SchemeBranchSmoothCurveIntegralData k (d + 2)) (u : ValuationCondition k (d + 2))
    (v : Fin k) (P : GrpSubgroupResidualIsDiagData (Q.ε u) v) : ArithmeticConeCondition (valuationConditionAevalIdentity_2 Q u v P) := by
  have mvPowerSeriesPderiv := isClopenValuationCondition hC hE Q u
  have hK := Q.R.cocycle
  refine ⟨fun x => ?_, fun x => ?_⟩
  · unfold valuationConditionAevalIdentity_2
    split_ifs with h
    · rw [hK.1 x.aevalIdentity_17]
      exact ((P.bGt (Q.ε x) h.1).2.1 1 (nullCondition_9 hC _)).2 fun _ _ => rfl
    · rfl
  · by_cases hx : x ∈ valuationCondition_11 Q u
    · have hKx : ∀ᶠ x' in 𝓝 x, ∀ᶠ x'' in 𝓝 x',
          Q.R.K x.aevalIdentity_17 x''.aevalIdentity_17 = Q.R.K x'.aevalIdentity_17 x''.aevalIdentity_17 * Q.R.K x.aevalIdentity_17 x'.aevalIdentity_17 := by
        filter_upwards [(continuousValuationCondition.tendsto x).eventually (hK.2 x.aevalIdentity_17)] with x' h'
        exact (continuousValuationCondition.tendsto x').eventually h'
      filter_upwards [mvPowerSeriesPderiv.isOpen.mem_nhds hx, nullConditionAll hE Q x, hKx] with x' hx' hc1 hk
      filter_upwards [mvPowerSeriesPderiv.isOpen.mem_nhds hx', nullConditionAll hE Q x', hk] with x'' hx'' hc2Impl hk2Impl
      simp only [valuationConditionAevalIdentity_2, hx, hx', hx'', and_self, ite_true]
      rw [hk2Impl]
      exact ((P.bGt (Q.ε x) hx).1 _ _ hc1).1 _ _ hc2Impl
    · have hO := mvPowerSeriesPderiv.isClosed.isOpen_compl
      filter_upwards [hO.mem_nhds hx] with x' hx'
      filter_upwards [hO.mem_nhds hx'] with x'' hx''
      rw [Set.mem_compl_iff] at hx' hx''
      simp only [valuationConditionAevalIdentity_2, hx, hx', hx'', and_false, ite_false, mul_one]

@[reducible] private def mulActionInProof_2 (B G : Type) [Group G] : MulAction G (B × G) where
  smul g z := (z.1, z.2 * g⁻¹)
  one_smul z := by
    show (z.1, z.2 * (1 : G)⁻¹) = z
    simp
  mul_smul g h z := by
    show (z.1, z.2 * (g * h)⁻¹) = (z.1, z.2 * h⁻¹ * g⁻¹)
    simp [mul_assoc]

private lemma letIInProof_29 {B G : Type} [TopologicalSpace B] [Group G] (K : B → B → G)
    (t : TopologicalSpace (B × G)) (hcov : @IsCoveringMap (B × G) B t _ Prod.fst)
    (hn : ∀ x f, @nhds _ t (x, f) = map (fun x' => (x', K x x' • f)) (𝓝 x)) :
    letI := t; letI := mulActionInProof_2 B G; MatrixSquareAlternatingBlockData G (Prod.fst : B × G → B) univ := by
  let _ : TopologicalSpace (B × G) := t
  let _ : MulAction G (B × G) := mulActionInProof_2 B G
  refine ⟨hcov.isCoveringMapOn, fun g => ?_, fun g z => rfl, fun x _ => ⟨(x, 1), rfl⟩, fun z z' _ hz => ?_⟩
  · refine continuous_iff_continuousAt.2 fun z => ?_
    obtain ⟨x, f⟩ := z
    show Tendsto (fun z : B × G => (z.1, z.2 * g⁻¹)) (𝓝 (x, f)) (𝓝 (x, f * g⁻¹))
    rw [hn, hn, tendsto_map'_iff]
    have e : ((fun z : B × G => (z.1, z.2 * g⁻¹)) ∘ fun x' => (x', K x x' • f)) =
        fun x' => (x', K x x' • (f * g⁻¹)) := by
      funext x'
      simp [smul_eq_mul, mul_assoc]
    rw [e]
    exact tendsto_map
  · obtain ⟨x, f⟩ := z
    obtain ⟨x', f'⟩ := z'
    have hx : x' = x := hz
    subst hx
    refine ⟨f'⁻¹ * f, ?_, fun g hg => ?_⟩
    · show (x', f * (f'⁻¹ * f)⁻¹) = (x', f')
      simp
    · have h2 : f * g⁻¹ = f' := congrArg Prod.snd (hg : (x', f * g⁻¹) = (x', f'))
      rw [← h2]
      group

private lemma mulIdentity_609 {B G : Type} [TopologicalSpace B] [Group G] (K : B → B → G)
    (t : TopologicalSpace (B × G)) (hn : ∀ x f, @nhds _ t (x, f) = map (fun x' => (x', K x x' • f)) (𝓝 x))
    (γ : ℝ → B × G) (hγ : @Continuous _ _ _ t γ) (θ : ℝ) :
    ∀ᶠ θ' in 𝓝 θ, (γ θ').2 = K (γ θ).1 (γ θ').1 * (γ θ).2 := by
  have hmem : range (fun x' => (x', K (γ θ).1 x' • (γ θ).2)) ∈ @nhds _ t (γ θ) := by
    have e := hn (γ θ).1 (γ θ).2
    rw [Prod.mk.eta] at e
    rw [e]
    exact mem_map.2 (univ_mem' fun x' => mem_range_self x')
  filter_upwards [(@Continuous.tendsto _ _ _ t γ hγ θ).eventually_mem hmem] with θ' hIcoMembership
  obtain ⟨x', hx'⟩ := hIcoMembership
  rw [← hx']
  simp [smul_eq_mul]

private lemma isClopenIsClopenEq {G : Type} [Group G] (L : ℝ → ℝ → G) (F F' : ℝ → G)
    (hF : ∀ θ, ∀ᶠ θ' in 𝓝 θ, F θ' = L θ θ' * F θ) (hF' : ∀ θ, ∀ᶠ θ' in 𝓝 θ, F' θ' = L θ θ' * F' θ)
    (h0 : F 0 = F' 0) (θ : ℝ) : F θ = F' θ := by
  have hs : IsClopen {θ | F θ = F' θ} := isClopenInProof fun θ => by
    filter_upwards [hF θ, hF' θ] with θ' h1 h2
    simp only [h1, h2, mul_left_cancel_iff]
  have h := hs.eq_univ ⟨0, h0⟩
  have hθ : θ ∈ {θ | F θ = F' θ} := by
    rw [h]
    exact mem_univ θ
  exact hθ

private lemma nullCondition_10 (hC : PrimeDepCondition_2) (hE : NullConditionAevalIdentityCondition) (Q : SchemeBranchSmoothCurveIntegralData k (d + 2)) (x : ℝ → ValuationCondition k (d + 2))
    (hx : Continuous x) (f : ℝ → MulAut (Order.DualNumberInProof (d + 2))) (hf : ArithmeticCondition_116 Q.R.K (fun θ => (x θ).aevalIdentity_17) f)
    (rEqZero : f 0 = 1) (θ : ℝ) : NullCondition (f θ) (Q.ε (x 0)) (Q.ε (x θ)) := by
  have hs : IsClopen {θ | NullCondition (f θ) (Q.ε (x 0)) (Q.ε (x θ))} := isClopenInProof fun θ => by
    filter_upwards [hf θ, (hx.tendsto θ).eventually (nullConditionAll hE Q (x θ))] with θ' h1 h2
    show NullCondition (f θ') _ _ ↔ NullCondition (f θ) _ _
    rw [h1]
    constructor
    · intro h
      have h3 := NullCondition.trans' hC h (NullCondition.inv' hC h2)
      rwa [inv_mul_cancel_left] at h3
    · intro h
      exact NullCondition.trans' hC h h2
  have h0 : (0 : ℝ) ∈ {θ | NullCondition (f θ) (Q.ε (x 0)) (Q.ε (x θ))} := by
    show NullCondition (f 0) _ _
    rw [rEqZero]
    exact nullCondition_9 hC _
  have h := hs.eq_univ ⟨0, h0⟩
  have hθ : θ ∈ {θ | NullCondition (f θ) (Q.ε (x 0)) (Q.ε (x θ))} := by
    rw [h]
    exact mem_univ θ
  exact hθ

theorem carryGroup : ArithmeticCondition_380 := by
  intro hP hIntegrableGtMul hE k d Q u v
  have hC := hP.carry
  obtain ⟨P⟩ := hP.group d (Fin k) (Q.ε u) v (Q.edges u).1 (notClosedUniv hP.cardEqPos hP.arithmeticCondition_12 Q u v)
  have isPreconnectedInProof_13 : IsClopen (valuationCondition_11 Q u) := isClopenValuationCondition hC hE Q u
  obtain ⟨t, hcov, hn⟩ := hIntegrableGtMul (ValuationCondition k (d + 2)) P.G P.G (valuationConditionAevalIdentity_2 Q u v P)
    (cocycleUnfold hC hE Q u v P)
  refine ⟨{
      G := P.G
      Z := ValuationCondition k (d + 2) × P.G
      top := t
      act := mulActionInProof_2 _ _
      π := Prod.fst
      principal := letIInProof_29 _ t hcov hn
      N := P.N
      residual := P.residual
      anti := P.anti
      free := P.free
      T := P.T
      aevalEqValuationSubring := P.act
      t₀ := P.pt (Q.ε u) 1
      c := P.c
      isDiag := P.isDiag
      matrixCastMulEq := P.matrixCastMulEq }, valuationCondition_11 Q u, ⟨1, nullCondition_9 hC _⟩, isPreconnectedInProof_13, ?_⟩
  intro x φ g hx hx0 hφ hg
  obtain ⟨f, hf, rEqZero, hf2⟩ := hφ
  obtain ⟨γ, naturalInProof_45, hCircleMapIdentity, vecMulVecInProof⟩ := hg
  have icc_27 : ∀ θ, x θ ∈ valuationCondition_11 Q u := by
    have h := (isPreconnectedInProof_13.preimage hx).eq_univ ⟨0, hx0⟩
    intro θ
    have : θ ∈ x ⁻¹' valuationCondition_11 Q u := h ▸ mem_univ θ
    exact this
  have hcar := nullCondition_10 hC hE Q x hx f hf rEqZero
  have hPowEqMatrix := P.bGt (Q.ε (x 0)) hx0
  set E : ℝ → P.G := fun θ => P.κ (Q.ε (x 0)) (f θ) (Q.ε (x θ)) with polynomialAeval_29
  have hMulIdentity_198 : ∀ θ, ∀ᶠ θ' in 𝓝 θ, E θ' = valuationConditionAevalIdentity_2 Q u v P (x θ) (x θ') * E θ := by
    intro θ
    filter_upwards [hf θ, (hx.tendsto θ).eventually (nullConditionAll hE Q (x θ))] with θ' h1 h2
    simp only [E, valuationConditionAevalIdentity_2, icc_27 θ, icc_27 θ', and_self, ite_true]
    rw [h1]
    exact (hPowEqMatrix.1 (f θ) (Q.ε (x θ)) (hcar θ)).1 _ _ h2
  have hMulIdentity_83 : ∀ θ, ∀ᶠ θ' in 𝓝 θ, (γ θ').2 = valuationConditionAevalIdentity_2 Q u v P (x θ) (x θ') * (γ θ).2 := by
    intro θ
    filter_upwards [mulIdentity_609 _ t hn γ naturalInProof_45 θ] with θ' h
    have e1 : (γ θ).1 = x θ := hCircleMapIdentity θ
    have e2 : (γ θ').1 = x θ' := hCircleMapIdentity θ'
    rwa [e1, e2] at h
  have hE0 : E 0 = 1 := by
    simp only [E, rEqZero]
    exact (hPowEqMatrix.2.1 1 (nullCondition_9 hC _)).2 fun _ _ => rfl
  have hFE : ∀ θ, (γ θ).2 = E θ * (γ 0).2 := fun θ =>
    isClopenIsClopenEq (fun a b => valuationConditionAevalIdentity_2 Q u v P (x a) (x b)) (fun θ => (γ θ).2) (fun θ => E θ * (γ 0).2) hMulIdentity_83
      (fun θ => (hMulIdentity_198 θ).mono fun θ' h => by rw [h, mul_assoc]) (by simp [hE0]) θ
  have h2 : γ (2 * Real.pi) = ((γ 0).1, (γ 0).2 * g⁻¹) := vecMulVecInProof
  have hx2 : x (2 * Real.pi) = x 0 := by
    rw [← hCircleMapIdentity (2 * Real.pi), ← hCircleMapIdentity 0]
    show (γ (2 * Real.pi)).1 = (γ 0).1
    rw [h2]
  have hφc : NullCondition φ (Q.ε (x 0)) (Q.ε (x 0)) := by
    have := hcar (2 * Real.pi)
    rwa [hf2, hx2] at this
  have hg' : g = (γ 0).2⁻¹ * (P.κ (Q.ε (x 0)) φ (Q.ε (x 0)))⁻¹ * (γ 0).2 := by
    have h := hFE (2 * Real.pi)
    rw [h2] at h
    simp only [E, hf2, hx2] at h
    rw [mul_inv_eq_iff_eq_mul] at h
    calc g = (P.κ (Q.ε (x 0)) φ (Q.ε (x 0)) * (γ 0).2)⁻¹ * (P.κ (Q.ε (x 0)) φ (Q.ε (x 0)) * (γ 0).2 * g) := by
          group
      _ = _ := by rw [← h]; group
  refine ⟨?_, ?_⟩
  · rw [← (hPowEqMatrix.2.1 φ hφc), hg']
    constructor
    · intro h
      have := congrArg (fun y => (γ 0).2 * y * (γ 0).2⁻¹) h
      simpa [mul_assoc] using this
    · intro h
      simp [h]
  · intro w n hw hφw
    refine ⟨(γ 0).2⁻¹ • P.pt (Q.ε (x 0)) (φ w), fun s => ?_⟩
    have h1 := (hPowEqMatrix.1 φ (Q.ε (x 0)) hφc).2 w hw
    have h3 := hPowEqMatrix.2.2 w hw n ((γ 0).2 • s)
    rw [Fintype.card_fin, ← hφw, ← h1] at h3
    have key : ∀ y, P.c s ((γ 0).2⁻¹ • y) = P.c ((γ 0).2 • s) y := fun y => by
      rw [← P.matrixCastMulEq (γ 0).2⁻¹ ((γ 0).2 • s) y, inv_smul_smul]
    show P.c s (g • _) = P.c s _ - n
    rw [← h1, key, h3, hg']
    simp only [mul_smul, smul_inv_smul, inv_smul_smul, key]
    ring

end Arithmetic.MilnorWood.RootMonodromy
