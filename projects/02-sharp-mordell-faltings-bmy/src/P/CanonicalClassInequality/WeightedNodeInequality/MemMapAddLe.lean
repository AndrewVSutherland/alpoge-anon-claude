import P.CanonicalClassInequality.IntersectionPairing.DValuationSurjective

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

variable {L Ω K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]

theorem AlgebraMapCondition_2.over {t : Ω} {b : FieldPointAbsoluteValueStrictData L t} {V : ValuationSubring K} (h : AlgebraMapCondition_2 b.1 V) : Over L Ω V := fun c => by
  apply h
  by_cases hc : c = 0
  · simp [hc]
  · exact (b.2.1 c hc).le

theorem overValuationSubring_2 : Over L Ω (⊤ : ValuationSubring K) := fun _ => ValuationSubring.mem_top _

theorem rootsInProof.mul {S T : Finset F} (h : rootsInProof S) (h' : rootsInProof T) : rootsInProof (S * T) :=
  let ⟨s, hs, h0⟩ := h
  let ⟨s', hs', h0Impl⟩ := h'
  ⟨s * s', Finset.mul_mem_mul hs hs', mul_ne_zero h0 h0Impl⟩

theorem oneMemOneOneNeZero : rootsInProof (1 : Finset F) := ⟨1, Finset.one_mem_one, one_ne_zero⟩

theorem oneNeZeroInProof_2 (u : F) : rootsInProof ({1, u} : Finset F) := ⟨1, by simp, one_ne_zero⟩

theorem rootsInProof.pow {S : Finset F} (h : rootsInProof S) (n : ℕ) : rootsInProof (S ^ n) := by
  induction n with
  | zero => simpa using oneMemOneOneNeZero
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem rootsInProof.inlMemInr {ι : Type} (s : Finset ι) {S : ι → Finset F} (h : ∀ i ∈ s, rootsInProof (S i)) : rootsInProof (∏ i ∈ s, S i) :=
  Finset.prod_induction _ _ (fun _ _ => rootsInProof.mul) oneMemOneOneNeZero h

theorem rootsInProof.evalIffFilter {S : Finset F} (h : rootsInProof S) : (fun s : S => (s : F)) ≠ 0 :=
  let ⟨s, hs, h0⟩ := h
  Function.ne_iff.mpr ⟨⟨s, hs⟩, h0⟩

section Mem

variable {W W' : Type} [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W'] {V : ValuationSubring K}
  {γ γ' : V.ValueGroup} {G G' : Set W} {w : W}

theorem addSubgroupSubsetClosureMem {c : K} {g : W} (hg : g ∈ G) (hc : V.valuation c ≤ γ) : c • g ∈ zModIff V γ G :=
  AddSubgroup.subset_closure ⟨c, g, hg, hc, rfl⟩

theorem gMembership_4 {g : W} (hg : g ∈ G) : g ∈ zModIff V 1 G := by
  simpa using addSubgroupSubsetClosureMem (V := V) (γ := 1) (c := 1) hg (by simp)

theorem hBoundInProof_5 {H : AddSubgroup W} (h : ∀ c : K, ∀ g ∈ G, V.valuation c ≤ γ → c • g ∈ H) : zModIff V γ G ≤ H :=
  (AddSubgroup.closure_le _).mpr fun _ ⟨c, g, hg, hc, e⟩ => e ▸ h c g hg hc

theorem hBoundLe (h : γ ≤ γ') (hG : G ⊆ G') : zModIff V γ G ≤ zModIff V γ' G' :=
  hBoundInProof_5 fun _ _ hg hc => addSubgroupSubsetClosureMem (hG hg) (hc.trans h)

theorem smulIff (a : K) (ha : V.valuation a * γ ≤ γ') (h : w ∈ zModIff V γ G) : a • w ∈ zModIff V γ' G :=
  hBoundInProof_5 (H := (zModIff V γ' G).comap (DistribSMul.toAddMonoidHom W a)) (fun c g hg hc => by
    change a • c • g ∈ zModIff V γ' G
    rw [smul_smul]
    exact addSubgroupSubsetClosureMem hg (by rw [map_mul]; exact (mul_le_mul' le_rfl hc).trans ha)) h

theorem mulBoundInProof_132 (hG : ∀ g ∈ G, g ∈ zModIff V γ' G') : zModIff V γ G ≤ zModIff V (γ * γ') G' :=
  hBoundInProof_5 fun c g hg hc => smulIff c (mul_le_mul' hc le_rfl) (hG g hg)

theorem specIffTop (f : W →ₗ[K] W') (h : w ∈ zModIff V γ G) : f w ∈ zModIff V γ (f '' G) :=
  hBoundInProof_5 (H := (zModIff V γ (f '' G)).comap f.toAddMonoidHom) (fun c g hg hc => by
    change f (c • g) ∈ zModIff V γ (f '' G)
    rw [map_smul]
    exact addSubgroupSubsetClosureMem ⟨g, hg, rfl⟩ hc) h

theorem algHomMemFieldRangeMem (f : W →ₗ[K] W') {z : W'} (h : z ∈ zModIff V γ (f '' G)) : ∃ w ∈ zModIff V γ G, f w = z :=
  hBoundInProof_5 (H := (zModIff V γ G).map f.toAddMonoidHom) (fun c _ hg hc => by
    obtain ⟨g, hg, rfl⟩ := hg
    exact ⟨c • g, addSubgroupSubsetClosureMem hg hc, by simp⟩) h

theorem yMemSubmodule_2 (h : w ∈ zModIff V γ G) : w ∈ Submodule.span K G :=
  hBoundInProof_5 (H := (Submodule.span K G).toAddSubgroup) (fun c _ hg _ => Submodule.smul_mem _ c (Submodule.subset_span hg)) h

theorem valuationLeMul_3 {S : Set K} {a : K} (hS : ∀ s ∈ S, V.valuation s ≤ γ') (h : a ∈ zModIff V γ S) :
    V.valuation a ≤ γ * γ' := by
  induction h using AddSubgroup.closure_induction with
  | mem _ h =>
    obtain ⟨c, g, hg, hc, rfl⟩ := h
    rw [smul_eq_mul, map_mul]
    exact mul_le_mul' hc (hS g hg)
  | zero => simp
  | add _ _ _ _ h h' => exact V.valuation.map_add_le h h'
  | neg _ _ h => rwa [Valuation.map_neg]

theorem ringHomIffBind {G : Finset W} : w ∈ zModIff V γ (G : Set W) ↔
    ∃ c : W → K, (∀ g ∈ G, V.valuation (c g) ≤ γ) ∧ w = ∑ g ∈ G, c g • g := by
  refine ⟨fun h => ?_, fun ⟨c, hc, e⟩ => e ▸ sum_mem fun g hg => addSubgroupSubsetClosureMem hg (hc g hg)⟩
  induction h using AddSubgroup.closure_induction with
  | mem _ h =>
    obtain ⟨c, g, hg, hc, rfl⟩ := h
    refine ⟨fun z => if z = g then c else 0, fun z _ => ?_, ?_⟩
    · by_cases h : z = g <;> simp [h, hc]
    · simp [ite_smul, Finset.mem_coe.mp hg]
  | zero => exact ⟨0, by simp, by simp⟩
  | add _ _ _ _ h h' =>
    obtain ⟨c, hc, rfl⟩ := h
    obtain ⟨c', hc', rfl⟩ := h'
    exact ⟨c + c', fun g hg => V.valuation.map_add_le (hc g hg) (hc' g hg), by
      simp [add_smul, Finset.sum_add_distrib]⟩
  | neg _ _ h =>
    obtain ⟨c, hc, rfl⟩ := h
    exact ⟨-c, fun g hg => by simpa using hc g hg, by simp⟩

theorem iffHBoundToAddSubgroup {G : Finset W} : w ∈ weierstrassPIdentity G V ↔ w ∈ zModIff V 1 (G : Set W) := by
  refine ⟨fun h => ?_, fun h => hBoundInProof_5 (H := (weierstrassPIdentity G V).toAddSubgroup) (fun c g hg hc => ?_) h⟩
  · induction h using Submodule.span_induction with
    | mem g hg => exact gMembership_4 hg
    | zero => exact zero_mem _
    | add _ _ _ _ h h' => exact add_mem h h'
    | smul a _ _ h => exact smulIff (a : K) (by simp) h
  · exact (weierstrassPIdentity G V).smul_mem ⟨c, (V.valuation_le_one_iff c).mp hc⟩ (Submodule.subset_span hg)

theorem mulMembership_13 {A : Type} [CommRing A] [Algebra K A] {G G' : Set A} {a a' : A} (h : a ∈ zModIff V γ G)
    (h' : a' ∈ zModIff V γ' G') : a * a' ∈ zModIff V (γ * γ') (G * G') := by
  refine hBoundInProof_5 (H := (zModIff V (γ * γ') (G * G')).comap (AddMonoidHom.mulRight a')) (fun c g hg hc => ?_) h
  change c • g * a' ∈ zModIff V (γ * γ') (G * G')
  rw [smul_mul_assoc]
  refine smulIff c (mul_le_mul' hc le_rfl) (hBoundLe le_rfl ?_ (specIffTop (LinearMap.mulLeft K g) h'))
  rintro _ ⟨g', hg', rfl⟩
  exact Set.mul_mem_mul hg hg'

end Mem

variable [Algebra F K]

theorem rootsInProof.integrableGtNorm {S : Finset F} (h : rootsInProof S) : (algebraMap F K ∘ fun s : S => (s : F)) ≠ 0 :=
  let ⟨s, hs, h0⟩ := h
  Function.ne_iff.mpr ⟨⟨s, hs⟩, by simpa using h0⟩

theorem sumEqZero_5 : sumInProof_7 K ([] : List F) = 0 := rfl

theorem sumIdentity_94 (u : F) (l : List F) : sumInProof_7 K (u :: l) = isAlgClosedIsLocalRing K {1, u} + sumInProof_7 K l := rfl

theorem sumIdentity_101 (l l' : List F) : sumInProof_7 K (l ++ l') = sumInProof_7 K l + sumInProof_7 K l' := by simp [sumInProof_7]

theorem monoIdentity_5 {σ : Type} [Fintype σ] (M : σ → IsPrimeTrdegCondition K) (α β : σ →₀ ℕ) : mono M (α + β) = mono M α + mono M β := by
  simp [mono, add_smul, Finset.sum_add_distrib]

theorem monoIdentity_7 {σ : Type} [Fintype σ] (M : σ → IsPrimeTrdegCondition K) (i : σ) : mono M (Finsupp.single i 1) = M i := by
  simp [mono, Finsupp.single_apply, ite_smul]

theorem monoIdentity_2 {σ : Type} [Fintype σ] (M : σ → IsPrimeTrdegCondition K) (E : IsPrimeTrdegCondition K) (α : σ →₀ ℕ) :
    mono (fun i => M i + E) α = mono M α + ((∑ i, α i : ℕ) : ℚ) • E := by
  simp [mono, Finset.sum_add_distrib, Finset.sum_smul]

variable {t : Ω} {x : K} {B : IsPrimeTrdegCondition K →ₗ[ℚ] IsPrimeTrdegCondition K →ₗ[ℚ] ℝ}

theorem valueNonneg_82 (hB : FinEffectiveFormFinsuppBundleData L t x B) {S : Finset F} (h : rootsInProof S) {D : IsPrimeTrdegCondition K} (hD : EffectiveFormImpl L Ω D) : 0 ≤ B (isAlgClosedIsLocalRing K S) D := by
  obtain ⟨T, -, e⟩ := univIdentity_7 (h.integrableGtNorm (K := K))
  rw [isAlgClosedIsLocalRing, e]
  exact hB.finInProof_2 T D hD

variable [IsAlgClosed K]

theorem supIdentity_11 {S : Finset F} (h : rootsInProof S) (V : ValuationSubring K) :
    logHeightLeFinrank_2 (isAlgClosedIsLocalRing K S) V = S.sup fun s => V.valuation (algebraMap F K s) := by
  rw [isAlgClosedIsLocalRing, idealInclusionEqUniv h.integrableGtNorm]
  exact Finset.sup_attach S fun s => V.valuation (algebraMap F K s)

theorem valuationBound_27 {S : Finset F} (h : rootsInProof S) (V : ValuationSubring K) {s : F} (hs : s ∈ S) :
    V.valuation (algebraMap F K s) ≤ logHeightLeFinrank_2 (isAlgClosedIsLocalRing K S) V :=
  supIdentity_11 h V ▸ Finset.le_sup (f := fun s => V.valuation (algebraMap F K s)) hs

theorem valuationIdentity_27 {S : Finset F} (h : rootsInProof S) (V : ValuationSubring K) :
    ∃ s ∈ S, V.valuation (algebraMap F K s) = logHeightLeFinrank_2 (isAlgClosedIsLocalRing K S) V := by
  obtain ⟨s, hs, e⟩ := Finset.exists_mem_eq_sup S ⟨_, h.choose_spec.1⟩ fun s => V.valuation (algebraMap F K s)
  exact ⟨s, hs, by rw [supIdentity_11 h, e]⟩

theorem maxIdentity_8 (u : F) (V : ValuationSubring K) : logHeightLeFinrank_2 (isAlgClosedIsLocalRing K {1, u}) V = max 1 (V.valuation (algebraMap F K u)) := by
  simp [supIdentity_11 (oneNeZeroInProof_2 u)]

theorem maxDistinct_2 (t : Ω) (V : ValuationSubring K) : logHeightLeFinrank_2 (ringHomBound K t) V = max 1 (V.valuation (algebraMap Ω K t)) := by
  rw [ringHomBound, idealInclusionEqUniv (Function.ne_iff.mpr ⟨0, by simp⟩)]
  simp [Fin.univ_succ]

theorem oneIdentity_71 (V : ValuationSubring K) : logHeightLeFinrank_2 (isAlgClosedIsLocalRing K (1 : Finset F)) V = 1 := by
  obtain ⟨s, hs, e⟩ := valuationIdentity_27 (K := K) (oneMemOneOneNeZero (F := F)) V
  rw [← e, Finset.mem_one.mp hs]; simp

theorem mulIdentity_151 {S T : Finset F} (h : rootsInProof S) (h' : rootsInProof T) (V : ValuationSubring K) :
    logHeightLeFinrank_2 (isAlgClosedIsLocalRing K (S * T)) V = logHeightLeFinrank_2 (isAlgClosedIsLocalRing K S) V * logHeightLeFinrank_2 (isAlgClosedIsLocalRing K T) V := by
  apply le_antisymm
  · obtain ⟨s, hs, e⟩ := valuationIdentity_27 (K := K) (h.mul h') V
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hs
    rw [← e, map_mul, map_mul]
    exact mul_le_mul' (valuationBound_27 h V ha) (valuationBound_27 h' V hb)
  · obtain ⟨a, ha, e⟩ := valuationIdentity_27 (K := K) h V
    obtain ⟨b, hb, e'⟩ := valuationIdentity_27 (K := K) h' V
    rw [← e, ← e', ← map_mul, ← map_mul]
    exact valuationBound_27 (h.mul h') V (Finset.mul_mem_mul ha hb)

theorem powIdentity_473 {S : Finset F} (h : rootsInProof S) (n : ℕ) (V : ValuationSubring K) :
    logHeightLeFinrank_2 (isAlgClosedIsLocalRing K (S ^ n)) V = logHeightLeFinrank_2 (isAlgClosedIsLocalRing K S) V ^ n := by
  induction n with
  | zero => simp [oneIdentity_71]
  | succ n ih => rw [pow_succ, mulIdentity_151 (h.pow n) h, ih, pow_succ]

theorem prodIdentity_122 {ι : Type} (s : Finset ι) {S : ι → Finset F} (h : ∀ i ∈ s, rootsInProof (S i)) (V : ValuationSubring K) :
    logHeightLeFinrank_2 (isAlgClosedIsLocalRing K (∏ i ∈ s, S i)) V = ∏ i ∈ s, logHeightLeFinrank_2 (isAlgClosedIsLocalRing K (S i)) V := by
  induction s using Finset.induction_on with
  | empty => simp [oneIdentity_71]
  | insert i s hi ih =>
    have h' : ∀ j ∈ s, rootsInProof (S j) := fun j hj => h j (by simp [hj])
    rw [Finset.prod_insert hi, Finset.prod_insert hi, mulIdentity_151 (h i (by simp)) (rootsInProof.inlMemInr s h'), ih h']

theorem readConditionGtProd {J : Type} [Fintype J] {S : J → Finset F} (h : ∀ j, rootsInProof (S j)) (α : J →₀ ℕ) :
    ReadCondition L Ω (mono (fun j => isAlgClosedIsLocalRing K (S j)) α) (isAlgClosedIsLocalRing K (∏ j, S j ^ α j)) := fun V _ => by
  rw [prodLeDegree, prodIdentity_122 _ fun j _ => (h j).pow _]
  exact Finset.prod_congr rfl fun j _ => (powIdentity_473 (h j) _ V).symm

theorem effectiveForm_6 {S : Finset F} (h : rootsInProof S) : EffectiveFormImpl L Ω (isAlgClosedIsLocalRing K S) :=
  let ⟨s, hs, h0⟩ := h
  valuationBound_29.mpr ⟨algebraMap F K s, by simpa using h0, fun V _ => valuationBound_27 h V hs⟩

theorem existsReadCondition_2 (l : List F) : ∃ S : Finset F, rootsInProof S ∧ ReadCondition L Ω (sumInProof_7 K l) (isAlgClosedIsLocalRing K S) := by
  induction l with
  | nil => exact ⟨1, oneMemOneOneNeZero, fun V _ => by rw [sumEqZero_5, oneIdentity_51, oneIdentity_71]⟩
  | cons u l ih =>
    obtain ⟨S, h, e⟩ := ih
    exact ⟨{1, u} * S, (oneNeZeroInProof_2 u).mul h, fun V hV => by rw [sumIdentity_94, addBound_14, mulIdentity_151 (oneNeZeroInProof_2 u) h, e V hV]⟩

omit [IsAlgClosed K] in
theorem submoduleInProof_43.congr {N N' : IsPrimeTrdegCondition K} (h : submoduleInProof_43 L Ω F N) (e : ReadCondition L Ω N' N) : submoduleInProof_43 L Ω F N' :=
  let ⟨S, T, a, b, c⟩ := h
  ⟨S, T, a, b, fun V hV => (e V hV).trans (c V hV)⟩

theorem submoduleInProof_139 {S : Finset F} (h : rootsInProof S) : submoduleInProof_43 L Ω F (isAlgClosedIsLocalRing K S) :=
  ⟨S, 1, h, oneMemOneOneNeZero, fun V _ => by rw [subIdentity_14, oneIdentity_71, div_one]⟩

omit [IsAlgClosed K] in
theorem submoduleInProof_375 : submoduleInProof_43 L Ω F (0 : IsPrimeTrdegCondition K) := ⟨1, 1, oneMemOneOneNeZero, oneMemOneOneNeZero, fun V _ => by rw [sub_self]⟩

theorem submoduleInProof_43.add {N N' : IsPrimeTrdegCondition K} (h : submoduleInProof_43 L Ω F N) (h' : submoduleInProof_43 L Ω F N') : submoduleInProof_43 L Ω F (N + N') :=
  let ⟨S, T, a, b, c⟩ := h
  let ⟨S', T', a', b', c'⟩ := h'
  ⟨S * S', T * T', a.mul a', b.mul b', fun V hV => by
    rw [addBound_14, c V hV, c' V hV, subIdentity_14, subIdentity_14, subIdentity_14, mulIdentity_151 a a', mulIdentity_151 b b', div_mul_div_comm]⟩

theorem submoduleInProof_43.existsCharZeroIsAlgClosed {N : IsPrimeTrdegCondition K} (h : submoduleInProof_43 L Ω F N) : submoduleInProof_43 L Ω F (-N) :=
  let ⟨S, T, a, b, c⟩ := h
  ⟨T, S, b, a, fun V hV => by rw [eqInvOfMulEqOneLeftAddBoundEq, c V hV, subIdentity_14, subIdentity_14, inv_div]⟩

theorem submoduleInProof_43.intermediateFieldGt {N N' : IsPrimeTrdegCondition K} (h : submoduleInProof_43 L Ω F N) (h' : submoduleInProof_43 L Ω F N') : submoduleInProof_43 L Ω F (N - N') := by
  simpa only [sub_eq_add_neg] using h.add h'.existsCharZeroIsAlgClosed

theorem submoduleInProof_43.valuationLeSize {N : IsPrimeTrdegCondition K} (h : submoduleInProof_43 L Ω F N) (n : ℕ) : submoduleInProof_43 L Ω F ((n : ℚ) • N) := by
  induction n with
  | zero => simpa using submoduleInProof_375
  | succ n ih => rw [Nat.cast_succ, add_smul, one_smul]; exact ih.add h

theorem submoduleInProof_43.mono {σ : Type} [Fintype σ] {M : σ → IsPrimeTrdegCondition K} (h : ∀ i, submoduleInProof_43 L Ω F (M i)) (α : σ →₀ ℕ) :
    submoduleInProof_43 L Ω F (mono M α) :=
  Finset.sum_induction _ _ (fun _ _ => submoduleInProof_43.add) submoduleInProof_375 fun i _ => (h i).valuationLeSize _

theorem submoduleInProof_412 (l : List F) : submoduleInProof_43 L Ω F (sumInProof_7 K l) :=
  let ⟨_, h, e⟩ := existsReadCondition_2 (L := L) (Ω := Ω) (K := K) l
  (submoduleInProof_139 h).congr e

theorem effectiveForm_22 (l : List F) : EffectiveFormImpl L Ω (sumInProof_7 K l) :=
  let ⟨_, h, e⟩ := existsReadCondition_2 (L := L) (Ω := Ω) (K := K) l
  e.natDegreeNeEval.effectiveForm_2 (effectiveForm_6 h)

variable [Algebra Ω F] [IsScalarTower Ω F K] {y : F}

omit [IsAlgClosed K] in
theorem memSingletonAlgebraMapApply (hx : ElimInrCondition Ω x) (hy : algebraMap F K y = x) : AlgebraMapCondition_6 Ω [y] := fun u hu c e => by
  rw [List.mem_singleton.mp hu] at e
  apply hx.trans
  rw [← hy, e, ← IsScalarTower.algebraMap_apply]
  exact isAlgebraic_algebraMap c

omit [IsAlgClosed K] in
theorem finrankBound_5 [IrreducibleSubmoduleCondition Ω F] (hc : CardInjectiveSupportMonomialPrimes) (hx : ElimInrCondition Ω x) (hy : algebraMap F K y = x) :
    (1 : ℝ) ≤ finrank Ω⟮y⟯ F := by
  have := (hc.sumMax Ω F y (memSingletonAlgebraMapApply hx hy y (by simp))).1
  exact_mod_cast Module.finrank_pos

omit [IsAlgClosed K] in
theorem closedInProof_12 (N : IsPrimeTrdegCondition K) : ClosedImpl Ω (aevalNeIdeal F N) := fun V =>
  ⟨by simp [aevalNeIdeal], fun a ha b hb => by simpa [aevalNeIdeal] using V.valuation.map_add_le ha hb, fun c hc a ha => by
    simp only [aevalNeIdeal, Set.mem_setOf_eq, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
    exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).mpr hc)).trans ha⟩

omit [IsScalarTower Ω F K] in
theorem addGtN (N : IsPrimeTrdegCondition K) : CharZeroInjectiveCondition L Ω F (fun D => aevalNeIdeal F (N + D)) fun _ : Unit => N where
  statement_eq_proof_type D D' h V hV := by simp only [aevalNeIdeal, addBound_14, h V hV]
  down D u V φ h h' := by
    simp only [aevalNeIdeal, Set.mem_setOf_eq, ← add_assoc, addBound_14 (N + D), maxIdentity_8, smul_eq_mul, map_mul] at h h' ⊢
    rcases le_total (V.valuation (algebraMap F K u)) 1 with hu | hu
    · rwa [max_eq_left hu, mul_one] at h
    · rw [max_eq_right hu, mul_comm] at h'
      exact le_of_mul_le_mul_right h' (zero_lt_one.trans_le hu)
  up D u V φ h ψ h' := by
    simp only [aevalNeIdeal, Set.mem_setOf_eq, ← add_assoc, addBound_14 (N + D), maxIdentity_8, smul_eq_mul, map_add] at h h' ⊢
    refine V.valuation.map_add_le (h.trans (le_mul_of_one_le_right' (le_max_left _ _))) ?_
    rw [map_mul, map_mul, mul_comm]
    exact mul_le_mul' h' (le_max_right _ _)
  submoduleIdentity := ⟨inferInstance, fun _ => LinearMap.id, fun _ _ _ _ h => ⟨fun h => h (), fun _ _ => h⟩⟩

end Arithmetic.Parshin.LatticeChernInequality
