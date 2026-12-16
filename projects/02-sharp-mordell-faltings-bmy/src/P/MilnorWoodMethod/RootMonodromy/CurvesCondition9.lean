import P.MilnorWoodMethod.RootMonodromy.Curves

noncomputable section

open Set Filter Topology

namespace Arithmetic.MilnorWood.MarkedCurves.InjectiveElimCondition
open Arithmetic.MilnorWood.Order TranspositionSystems RootMonodromy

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

variable {k d n : ℕ}

private def valuationCondition_11 (Q : AllAllEqColData k d n) (u : AtTopMeasureCondition k (d + 2) n) : Set (AtTopMeasureCondition k (d + 2) n) := {x | ∃ β, NullCondition β (Q.ε' x) (Q.ε' u)}

private lemma nullConditionAll (hE : NullConditionAllCondition) (Q : AllAllEqColData k d n) (x : AtTopMeasureCondition k (d + 2) n) :
    ∀ᶠ y in 𝓝 x, NullCondition (Q.R'.K (Q.all x) (Q.all y)) (Q.ε' x) (Q.ε' y) :=
  (hE k d n Q).1 x

private lemma isClopenValuationCondition (hC : PrimeDepCondition_2) (hE : NullConditionAllCondition) (Q : AllAllEqColData k d n) (u : AtTopMeasureCondition k (d + 2) n) :
    IsClopen (valuationCondition_11 Q u) := by
  refine isClopenInProof fun x => ?_
  filter_upwards [nullConditionAll hE Q x] with y hy
  simp only [valuationCondition_11, mem_ofPred_eq]
  constructor
  · rintro ⟨β, hβ⟩
    exact ⟨β * Q.R'.K (Q.all x) (Q.all y), NullCondition.trans' hC hy hβ⟩
  · rintro ⟨β, hβ⟩
    exact ⟨β * (Q.R'.K (Q.all x) (Q.all y))⁻¹, NullCondition.trans' hC (NullCondition.inv' hC hy) hβ⟩

private def valuationConditionAevalIdentity_2 (Q : AllAllEqColData k d n) (u : AtTopMeasureCondition k (d + 2) n) (v : Fin k) (P : GrpSubgroupResidualIsDiagData (Q.ε' u) v) (x y : AtTopMeasureCondition k (d + 2) n) : P.G :=
  open Classical in
  if x ∈ valuationCondition_11 Q u ∧ y ∈ valuationCondition_11 Q u then P.κ (Q.ε' x) (Q.R'.K (Q.all x) (Q.all y)) (Q.ε' y) else 1

private lemma cocycleUnfold (hC : PrimeDepCondition_2) (hE : NullConditionAllCondition) (Q : AllAllEqColData k d n) (hallImpl : Continuous Q.all)
    (u : AtTopMeasureCondition k (d + 2) n) (v : Fin k) (P : GrpSubgroupResidualIsDiagData (Q.ε' u) v) : ArithmeticConeCondition (valuationConditionAevalIdentity_2 Q u v P) := by
  have mvPowerSeriesPderiv := isClopenValuationCondition hC hE Q u
  have hK := Q.R'.cocycle
  refine ⟨fun x => ?_, fun x => ?_⟩
  · unfold valuationConditionAevalIdentity_2
    split_ifs with h
    · rw [hK.1 (Q.all x)]
      exact ((P.bGt (Q.ε' x) h.1).2.1 1 (nullCondition_9 hC _)).2 fun _ _ => rfl
    · rfl
  · by_cases hx : x ∈ valuationCondition_11 Q u
    · have hKx : ∀ᶠ x' in 𝓝 x, ∀ᶠ x'' in 𝓝 x',
          Q.R'.K (Q.all x) (Q.all x'') = Q.R'.K (Q.all x') (Q.all x'') * Q.R'.K (Q.all x) (Q.all x') := by
        filter_upwards [(hallImpl.tendsto x).eventually (hK.2 (Q.all x))] with x' h'
        exact (hallImpl.tendsto x').eventually h'
      filter_upwards [mvPowerSeriesPderiv.isOpen.mem_nhds hx, nullConditionAll hE Q x, hKx] with x' hx' hc1 hk
      filter_upwards [mvPowerSeriesPderiv.isOpen.mem_nhds hx', nullConditionAll hE Q x', hk] with x'' hx'' hc2Impl hk2Impl
      simp only [valuationConditionAevalIdentity_2, hx, hx', hx'', and_self, ite_true]
      rw [hk2Impl]
      exact ((P.bGt (Q.ε' x) hx).1 _ _ hc1).1 _ _ hc2Impl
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

private lemma nullCondition_10 (hC : PrimeDepCondition_2) (hE : NullConditionAllCondition) (Q : AllAllEqColData k d n) (x : ℝ → AtTopMeasureCondition k (d + 2) n)
    (hx : Continuous x) (f : ℝ → MulAut (Order.DualNumberInProof (d + n + 2))) (hf : ArithmeticCondition_116 Q.R'.K (Q.all ∘ x) f)
    (rEqZero : f 0 = 1) (θ : ℝ) : NullCondition (f θ) (Q.ε' (x 0)) (Q.ε' (x θ)) := by
  have hs : IsClopen {θ | NullCondition (f θ) (Q.ε' (x 0)) (Q.ε' (x θ))} := isClopenInProof fun θ => by
    filter_upwards [hf θ, (hx.tendsto θ).eventually (nullConditionAll hE Q (x θ))] with θ' h1 h2
    show NullCondition (f θ') _ _ ↔ NullCondition (f θ) _ _
    simp only [Function.comp_apply] at h1
    rw [h1]
    constructor
    · intro h
      have h3 := NullCondition.trans' hC h (NullCondition.inv' hC h2)
      rwa [inv_mul_cancel_left] at h3
    · intro h
      exact NullCondition.trans' hC h h2
  have h0 : (0 : ℝ) ∈ {θ | NullCondition (f θ) (Q.ε' (x 0)) (Q.ε' (x θ))} := by
    show NullCondition (f 0) _ _
    rw [rEqZero]
    exact nullCondition_9 hC _
  have h := hs.eq_univ ⟨0, h0⟩
  have hθ : θ ∈ {θ | NullCondition (f θ) (Q.ε' (x 0)) (Q.ε' (x θ))} := by
    rw [h]
    exact mem_univ θ
  exact hθ

theorem curvesCondition_14 : CurvesCondition_18 := by
  intro fieldEqCorollaries filterTop_3 hJImpl hE k d n Q u v
  have hP := fieldEqCorollaries.orderFilter
  have hIntegrableGtMul := fieldEqCorollaries.nestedInProof_7
  have hC := hP.carry
  have isCoprimeIdeal_4 := hJImpl k d n Q
  obtain ⟨P⟩ := filterTop_3.eraseInProof_9 (d + n) (Fin k) (Q.ε' u) v (isCoprimeIdeal_4.2 u).1 ((isCoprimeIdeal_4.2 u).2.1 v).2
  have isPreconnectedInProof_13 : IsClopen (valuationCondition_11 Q u) := isClopenValuationCondition hC hE Q u
  obtain ⟨t, hcov, hn⟩ := hIntegrableGtMul (AtTopMeasureCondition k (d + 2) n) P.G P.G (valuationConditionAevalIdentity_2 Q u v P)
    (cocycleUnfold hC hE Q isCoprimeIdeal_4.1 u v P)
  refine ⟨{
      G := P.G
      Z := AtTopMeasureCondition k (d + 2) n × P.G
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
      t₀ := P.pt (Q.ε' u) 1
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
  have hPowEqMatrix := P.bGt (Q.ε' (x 0)) hx0
  set E : ℝ → P.G := fun θ => P.κ (Q.ε' (x 0)) (f θ) (Q.ε' (x θ)) with polynomialAeval_29
  have hMulIdentity_198 : ∀ θ, ∀ᶠ θ' in 𝓝 θ, E θ' = valuationConditionAevalIdentity_2 Q u v P (x θ) (x θ') * E θ := by
    intro θ
    filter_upwards [hf θ, (hx.tendsto θ).eventually (nullConditionAll hE Q (x θ))] with θ' h1 h2
    simp only [E, valuationConditionAevalIdentity_2, icc_27 θ, icc_27 θ', and_self, ite_true]
    rw [h1]
    exact (hPowEqMatrix.1 (f θ) (Q.ε' (x θ)) (hcar θ)).1 _ _ h2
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
  have hφc : NullCondition φ (Q.ε' (x 0)) (Q.ε' (x 0)) := by
    have := hcar (2 * Real.pi)
    rwa [hf2, hx2] at this
  have hg' : g = (γ 0).2⁻¹ * (P.κ (Q.ε' (x 0)) φ (Q.ε' (x 0)))⁻¹ * (γ 0).2 := by
    have h := hFE (2 * Real.pi)
    rw [h2] at h
    simp only [E, hf2, hx2] at h
    rw [mul_inv_eq_iff_eq_mul] at h
    calc g = (P.κ (Q.ε' (x 0)) φ (Q.ε' (x 0)) * (γ 0).2)⁻¹ * (P.κ (Q.ε' (x 0)) φ (Q.ε' (x 0)) * (γ 0).2 * g) := by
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
    refine ⟨(γ 0).2⁻¹ • P.pt (Q.ε' (x 0)) (φ w), fun s => ?_⟩
    have h1 := (hPowEqMatrix.1 φ (Q.ε' (x 0)) hφc).2 w hw
    have h3 := hPowEqMatrix.2.2 w hw n ((γ 0).2 • s)
    rw [Fintype.card_fin, ← hφw, ← h1] at h3
    have key : ∀ y, P.c s ((γ 0).2⁻¹ • y) = P.c ((γ 0).2 • s) y := fun y => by
      rw [← P.matrixCastMulEq (γ 0).2⁻¹ ((γ 0).2 • s) y, inv_smul_smul]
    show P.c s (g • _) = P.c s _ - n
    rw [← h1, key, h3, hg']
    simp only [mul_smul, smul_inv_smul, inv_smul_smul, key]
    ring
end Arithmetic.MilnorWood.MarkedCurves.InjectiveElimCondition
