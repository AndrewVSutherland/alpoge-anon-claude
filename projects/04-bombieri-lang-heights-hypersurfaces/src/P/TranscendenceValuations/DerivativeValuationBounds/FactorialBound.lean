import P.TranscendenceValuations.DerivativeValuationBounds.RelativeInequalityAt

set_option autoImplicit false
noncomputable section
namespace UniformBounds.InjectiveOfLinearIndependentIsTheory
open IntermediateField GT ValuationHeightToolkit UniformBoundedness.ReductionModP.J Set
variable {k K σ τ ι κ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  [Fintype ι] [Fintype κ]

lemma finrankEqSubmodule {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (a d h h' J : Γ) (m l : ℕ) (h1 : 1 ≤ h) (h1Impl : 1 ≤ h')
    (ha : a ≤ h⁻¹ * J ^ m) (hd : d * h' ≤ h ^ l) : d * a ^ (l + 1) ≤ h'⁻¹ * J ^ (m * (l + 1)) := by
  have ha' := (le_inv_mul_iff₀ (zero_lt_one.trans_le h1)).1 ha
  refine (le_inv_mul_iff₀ (zero_lt_one.trans_le h1Impl)).2 ?_
  calc h' * (d * a ^ (l + 1)) = d * h' * a ^ (l + 1) := by rw [← mul_assoc, mul_comm h']
    _ ≤ h ^ (l + 1) * a ^ (l + 1) := mul_le_mul' (hd.trans (pow_le_pow_right₀ h1 (Nat.le_succ l))) le_rfl
    _ = (h * a) ^ (l + 1) := (mul_pow _ _ _).symm
    _ ≤ (J ^ m) ^ (l + 1) := pow_le_pow_left' ha' _
    _ = J ^ (m * (l + 1)) := (pow_mul _ _ _).symm

lemma oneBound_2 (b : ι → K) (O : ValuationSubring K) : 1 ≤ ht b O := le_max_left _ _

lemma valuePos_14 (b : ι → K) (O : ValuationSubring K) : 0 < ht b O := zero_lt_one.trans_le (oneBound_2 b O)

lemma heightBound (b : ι → K) (O : ValuationSubring K) (i : ι) : O.valuation (b i) ≤ ht b O :=
  le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (b i)) (Finset.mem_univ i))

lemma logIdentity_2 (b : ι → K) (O : ValuationSubring K) : ht b O = 1 ∨ ∃ i, ht b O = O.valuation (b i) := by
  rcases le_or_gt (valueGroupInProof O b) 1 with h | h
  · exact Or.inl (max_eq_left h)
  · obtain ⟨i, hi, -⟩ := (Finset.lt_sup_iff (f := fun i => O.valuation (b i))).1 h
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup _ ⟨i, hi⟩ fun i => O.valuation (b i)
    exact Or.inr ⟨j, (max_eq_right h.le).trans hj⟩

lemma injectiveIff {n : ℕ} (D : Fin n → Derivation k K K) (m : ℕ) (g : K) :
    Regular D m g ↔ ∀ O, KillKillData k O → ∃ u : Fin n → K, (∀ i, u i ∈ O) ∧ O.valuation g ≤ O.valuation (evalInProof D u) ^ m := by
  refine forall_congr' fun O => ⟨fun h hO => ?_, fun h h1 h2 => ?_⟩
  · obtain ⟨a, u, hg⟩ := h hO.1 hO.2
    refine ⟨fun i => u i, fun i => (u i).2, ?_⟩
    rw [← map_pow]
    exact (O.valuation_le_iff _ _).2 ⟨a, hg.symm⟩
  · obtain ⟨u, hu, hg⟩ := h ⟨h1, h2⟩
    rw [← map_pow] at hg
    obtain ⟨a, ha⟩ := (O.valuation_le_iff _ _).1 hg
    exact ⟨a, fun i => ⟨u i, hu i⟩, ha.symm⟩

lemma regularIff {n : ℕ} (D : Fin n → Derivation k K K) (z : ι → K) (m : ℕ) (g : K) :
    (Regular D m g ∧ ∀ i, Regular D m (g * z i)) ↔ TwoFamGenSymData D m (fun O => (ht z O)⁻¹) g := by
  simp only [injectiveIff]
  refine ⟨fun h O hO => ?_, fun h => ⟨fun O hO => ?_, fun i O hO => ?_⟩⟩
  · rcases logIdentity_2 z O with h1 | ⟨i, h1⟩
    · obtain ⟨u, hu, h2⟩ := h.1 O hO
      refine ⟨u, hu, (le_inv_mul_iff₀ (valuePos_14 z O)).2 ?_⟩
      rwa [h1, one_mul]
    · obtain ⟨u, hu, h2⟩ := h.2 i O hO
      refine ⟨u, hu, (le_inv_mul_iff₀ (valuePos_14 z O)).2 ?_⟩
      rwa [h1, mul_comm, ← map_mul]
  · obtain ⟨u, hu, h2⟩ := h O hO
    exact ⟨u, hu, (le_mul_of_one_le_left' (oneBound_2 z O)).trans ((le_inv_mul_iff₀ (valuePos_14 z O)).1 h2)⟩
  · obtain ⟨u, hu, h2⟩ := h O hO
    refine ⟨u, hu, le_trans ?_ ((le_inv_mul_iff₀ (valuePos_14 z O)).1 h2)⟩
    rw [map_mul, mul_comm]
    exact mul_le_mul' (heightBound z O i) le_rfl

lemma differentiableAtEqToP [CharZero k] (hS : IdealValuationSubringCondition_3) {z : σ → K} {D : σ → Derivation k K K} {y : τ → K} {D' : τ → Derivation k K K}
    (hD : subringInProof_4 z D) (hD' : subringInProof_4 y D') : ∃ φ ≠ (0 : K), ∀ m w g, TwoFamGenSymData D m w g → TwoFamGenSymData D' m w (φ ^ m * g) := by
  obtain ⟨φ, h0, h⟩ := hS k k K K (AlgHom.id k K) σ τ z D y D' hD hD' ⟨fun x =>
    isAlgebraic_algebraMap (⟨x, subset_adjoin k _ ⟨x, rfl⟩⟩ : adjoin k (range (AlgHom.id k K)))⟩
  refine ⟨φ, h0, fun m w g hg O hO => ?_⟩
  obtain ⟨u, hu, h1⟩ := hg O hO
  obtain ⟨u', hu', h2⟩ := h O hO u hu
  rw [one_mul, pow_one, AlgHom.id_apply, map_mul] at h2
  refine ⟨u', hu', ?_⟩
  calc O.valuation (φ ^ m * g) = O.valuation φ ^ m * O.valuation g := by rw [map_mul, map_pow]
    _ ≤ O.valuation φ ^ m * (w O * O.valuation (evalInProof D u) ^ m) := mul_le_mul' le_rfl h1
    _ = w O * (O.valuation φ * O.valuation (evalInProof D u)) ^ m := by rw [mul_pow, mul_left_comm]
    _ ≤ w O * O.valuation (evalInProof D' u') ^ m := mul_le_mul' le_rfl (pow_le_pow_left' h2 m)

lemma subMembership [CharZero k] (hL : SubringSubCondition) {D : σ → Derivation k K K} (y : ι → K) (x : κ → K)
    (ha : ∀ i, IsAlgebraic (adjoin k (range y)) (x i)) {m : ℕ} (hm : 0 < m) {g : K} (hg : g ≠ 0)
    (h : TwoFamGenSymData D m (fun O => (ht y O)⁻¹) g) : ∃ m > 0, ∃ g ≠ 0, TwoFamGenSymData D m (fun O => (ht x O)⁻¹) g := by
  obtain ⟨d, hd, l, hl⟩ := hL k K ι κ y x ha
  refine ⟨m * (l + 1), Nat.mul_pos hm l.succ_pos, d * g ^ (l + 1), mul_ne_zero hd (pow_ne_zero _ hg), fun O hO => ?_⟩
  obtain ⟨u, hu, h1⟩ := h O hO
  refine ⟨u, hu, ?_⟩
  rw [map_mul, map_pow]
  exact finrankEqSubmodule _ _ _ _ _ m l (oneBound_2 y O) (oneBound_2 x O) h1 (hl O hO.2)

theorem factorialBound (hS : UniformBounds.IdealValuationSubringCondition_3) (hL : UniformBounds.SubringSubCondition) : UniformBounds.NumberFieldFinrankCondition_2 := by
  intro k K _ _ _ _ hfg σ _ _ z D hD ι _ x
  constructor
  · rintro ⟨-, n, y, D', m, g, tb, du, hm, hg, hr⟩
    have hD' : subringInProof_4 y D' := ⟨hfg, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩
    obtain ⟨φ, h0, h⟩ := differentiableAtEqToP hS hD' hD
    exact subMembership hL y x (fun i => tb.isAlgebraic_field.isAlgebraic _) hm (mul_ne_zero (pow_ne_zero m h0) hg)
      (h m _ g ((regularIff D' y m g).1 hr))
  · intro ha m hm g hg hG
    obtain ⟨n, ⟨e⟩⟩ : ∃ n, Nonempty (Fin n ≃ σ) := ⟨_, ⟨(Fintype.equivFin σ).symm⟩⟩
    have hD' : subringInProof_4 (z ∘ e) (D ∘ e) := ⟨hfg, (isTranscendenceBasis_equiv e).2 hD.tb, fun a b => by
      simp only [Function.comp_apply, hD.dual, e.injective.eq_iff]⟩
    obtain ⟨φ, h0, h⟩ := differentiableAtEqToP hS hD hD'
    obtain ⟨m', hm', g', hg', hG'⟩ := subMembership hL x (z ∘ e) (fun i => ha.isAlgebraic _) hm
      (mul_ne_zero (pow_ne_zero m h0) hg) (h m _ g hG)
    exact ⟨hfg, n, z ∘ e, D ∘ e, m', g', hD'.tb, Matrix.ext fun a b => (hD'.dual a b).trans Matrix.one_apply.symm, hm', hg',
      (regularIff _ _ m' g').2 hG'⟩

end UniformBounds.InjectiveOfLinearIndependentIsTheory
