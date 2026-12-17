import P.TranscendenceValuations.ResidueMaps.SubalgebraAckMembershipCondition
import P.TranscendenceValuations.ResidueMaps.TransitionMap
set_option autoImplicit false

noncomputable section
namespace UniformPoints.IsTranscendenceBasisNotGeTheory.C
open UniformBounds Set Filter
open ValuationHeightToolkit (Over)
open UniformBoundedness.ReductionModP.J (evalInProof)
variable {k K σ : Type} [Field k] [Field K] [Algebra k K] {O O' : ValuationSubring K} {π π' h : K}

theorem finrankEqSubmodule (d : KillKillData k O) (u : IooCarrierCondition O π) {a : K} (m : a ∈ O) (n : a ≠ 0) : ∃ c, O.valuation a = O.valuation π ^ c := by
  have := d.1
  obtain ⟨ϖ, i⟩ := IsDiscreteValuationRing.exists_irreducible O
  have p : ∀ a ∈ O, a ≠ 0 → ∃ c, O.valuation a = O.valuation ϖ ^ c := fun a m n => by
    obtain ⟨c, v, e⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (x := (⟨a, m⟩ : O)) (fun e => n (congrArg Subtype.val e)) i
    exact ⟨c, by simpa using congrArg (fun x : O => O.valuation x) e⟩
  have l : O.valuation ϖ < 1 := (O.valuation_lt_one_iff ϖ).1 i.not_isUnit
  obtain ⟨c, e⟩ := p π ((O.valuation_le_one_iff π).1 u.2.1.le) u.1
  rw [le_antisymm (e.trans_le (pow_le_of_le_one zero_le l.le fun z => u.2.1.ne (by rw [e, z, pow_zero]))) (u.2.2 _ l)]
  exact p a m n
theorem valuationBound_14 (d : KillKillData k O) (u : IooCarrierCondition O π) (l : O.valuation h < 1) (ψ : K) : ∀ᶠ n in atTop, h ^ n * ψ ∈ O := by
  by_cases m : ψ ∈ O
  · exact .of_forall fun n => mul_mem (pow_mem ((O.valuation_le_one_iff h).1 l.le) n) m
  have n : ψ ≠ 0 := fun z => m (z ▸ O.zero_mem)
  obtain ⟨c, e⟩ := finrankEqSubmodule d u ((O.mem_or_inv_mem ψ).resolve_left m) (inv_ne_zero n)
  refine (eventually_ge_atTop c).mono fun n' q => (O.valuation_le_one_iff _).1 ?_
  rw [← map_one O.valuation, ← inv_mul_cancel₀ n, map_mul, map_mul, map_pow, e]
  exact mul_le_mul' ((pow_le_pow_left' (u.2.2 h l) _).trans (pow_le_pow_right_of_le_one' u.2.1.le q)) le_rfl
theorem matrixAckMembership {a : K} (n : a ∉ O) : O.valuation a⁻¹ < 1 := by
  rw [map_inv₀]
  exact inv_lt_one_of_one_lt₀ (not_le.1 (mt (O.valuation_le_one_iff a).1 n))
theorem top (d : KillKillData k O) (u : IooCarrierCondition O π) (u' : IooCarrierCondition O' π') (l : O ≤ O') : O = O' := le_antisymm l fun a m => by_contra fun n => by
  obtain ⟨c, q⟩ := (valuationBound_14 d u (matrixAckMembership n) π'⁻¹).exists
  have := (O'.valuation_le_one_iff _).2 (mul_mem (pow_mem m c) (l q))
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ fun z : a = 0 => n (z ▸ O.zero_mem), one_pow, one_mul, map_inv₀] at this
  exact u'.2.1.not_ge ((inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 u'.1))).1 this)
variable [CharZero k]
theorem eNNRealIdentity {S : Type} [Fintype S] {P : S → ValuationSubring K} (i : P.Injective) (d : ∀ s, KillKillData k (P s) ∧ ∃ π, IooCarrierCondition (P s) π) (s : S) {Ψ : Set K} (f : Ψ.Finite) :
    ∃ ρ, (P s).valuation ρ = 1 ∧ ∀ s' ≠ s, ∀ ψ ∈ Ψ, ρ * ψ ∈ P s' := by
  classical
  have : ∀ s', ∃ h, (P s).valuation h = 1 ∧ (∀ r, (P r).valuation h ≤ 1) ∧ (s' ≠ s → (P s').valuation h < 1) := fun s' => by
    by_cases e : s' = s
    · exact ⟨1, map_one _, fun _ => (map_one _).le, fun n => (n e).elim⟩
    obtain ⟨x, m, n⟩ := SetLike.not_le_iff_exists.1 fun l => e (i (top (d s).1 (d s).2.choose_spec (d s').2.choose_spec l)).symm
    obtain ⟨c, q⟩ := (finite_iUnion fun r => Set.Subsingleton.finite (s := {c : k | (P r).valuation (x - algebraMap k K c) < 1}) fun c p c' p' => by_contra fun z => by
      have := mul_lt_one_of_lt_of_le ((P r).valuation.map_sub_lt p' p) (((P r).valuation_le_one_iff _).2 ((d r).1.2 (c - c')⁻¹))
      rw [sub_sub_sub_cancel_left, ← map_sub, ← map_mul, ← map_mul, mul_inv_cancel₀ (sub_ne_zero.2 z), map_one, map_one] at this
      exact this.false).exists_notMem
    replace q : ∀ r, 1 ≤ (P r).valuation (x - algebraMap k K c) := fun r => not_lt.1 fun l => q (mem_iUnion.2 ⟨r, l⟩)
    refine ⟨(x - algebraMap k K c)⁻¹, ?_, fun r => (map_inv₀ _ _).trans_le (inv_le_one_of_one_le₀ (q r)), fun _ => matrixAckMembership fun z => n (sub_add_cancel x _ ▸ add_mem z ((d s').1.2 c))⟩
    rw [map_inv₀, le_antisymm (((P s).valuation_le_one_iff _).2 (sub_mem m ((d s).1.2 c))) (q s), inv_one]
  choose h a b c using this
  obtain ⟨n, q⟩ := (eventually_all.2 fun s' : {s' // s' ≠ s} => (eventually_all_finite f).2 fun ψ _ => valuationBound_14 (h := ∏ r, h r) (d s').1 (d s').2.choose_spec (by
    rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s'.1)]
    exact mul_lt_one_of_lt_of_le (c _ s'.2) (Finset.prod_le_one' fun r _ => b r _)) ψ).exists
  exact ⟨_, by simp only [map_pow, map_prod, a, Finset.prod_const_one, one_pow], fun s' e => q ⟨s', e⟩⟩
variable [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} {μ : ValuationSubring K → ℕ} {ν m : ℕ} {g g' : K} {γ γ' : O.ValueGroup}
variable (D ν O m g γ) in
def subringInProof_2 : Prop := ∀ π, IooCarrierCondition O π → BoundedByJacobianPower D O m (g * π ^ ν) γ
omit [CharZero k] in
theorem subringInProof_2.smul (a : subringInProof_2 O D ν m g γ) (l : O.valuation h * γ ≤ γ') (e : g' = h * g) : subringInProof_2 O D ν m g' γ' := fun π u => by
  rw [e, mul_assoc]
  exact (a π u).smul l
omit [CharZero k] in
theorem subringInProof_2.smImpl {γ : O.ValueGroup} (a : subringInProof_2 O D ν m g γ) (l : h ∈ O) (e : g' = h * g) : subringInProof_2 O D ν m g' γ := a.smul (mul_le_of_le_one_left' ((O.valuation_le_one_iff h).2 l)) e
variable (f : subringInProof_4 z D)
include f
theorem subringIffValuation (uniformBounds_2 : RelativeInequalityAtCardCondition) (d : KillKillData k O) {u : σ → K} {i : σ} (v : IsTranscendenceBasisValuation k O u i) (w : IooCarrierCondition O (u i)) (e : μ O = 0) :
    subringInProof_2 O D (m - m ⌈/⌉ μ O) m g 1 ↔ O.valuation (g * u i ^ m) ≤ O.valuation (evalInProof D u ^ m) := by
  have a := fun g => (uniformBounds_2 k K f.fg σ z D f O d).2.1 u i m g 1 v w
  rw [e, ceilDiv_zero, Nat.sub_zero, map_pow, ← one_mul (O.valuation (evalInProof D u) ^ m)]
  refine ⟨fun h => (a _).1 (h _ w), fun h π p => (a _).2 (le_trans ?_ h)⟩
  rw [map_mul, map_mul, map_pow, map_pow]
  exact mul_le_mul' le_rfl (pow_le_pow_left' (w.2.2 π p.2.1) m)
theorem factorialBound (uniformBounds_4 : SubmoduleSubalgebraCondition) (subMembership : SubringSubCondition) {l : ℕ} (analyticAtInProof : 0 < l) {y : σ → K} (tb : IsTranscendenceBasis k y) (g0Impl : g ≠ 0) (hg : ∀ a ∈ insert 1 (range y), subalgebraInProof_8 D μ l (fun _ => 1) (g * a))
    {Φ : Set K} (singleMembership : Φ.Finite) : ∃ m > 0, ∃ t ≠ 0, ∀ φ ∈ Φ, subalgebraInProof_8 D μ m (fun _ => 1) (φ * t) := by
  have := singleMembership.fintype
  obtain ⟨d, d0, L, q⟩ := subMembership k K σ Φ y Subtype.val fun _ => tb.isAlgebraic_field.1 _
  refine ⟨l * (L + 1), by positivity, d * g ^ (L + 1), mul_ne_zero d0 (pow_ne_zero _ g0Impl), fun φ p O o => ?_⟩
  obtain ⟨a, s, a0, e⟩ := valuationDistinct y O
  have r : ∀ n, subalgebraInProof_8 D μ (l * (n + 1)) (fun _ => 1) ((g * a) ^ n * g) := fun n => by
    induction n with
    | zero => simpa using hg 1 (mem_insert _ _)
    | succ n ih => simpa only [mul_one, pow_succ, mul_right_comm _ g, Nat.mul_succ l (n + 1)] using ((uniformBounds_4 k K f.fg σ z D f μ _ _).2.2 _ ih).1 _ _ _ (hg a s)
  refine subringInProof_2.smImpl (r L O o) (h := d * φ / a ^ L) ((O.valuation_le_one_iff _).1 ?_) (by rw [mul_pow]; field_simp; ring)
  rw [map_div₀, map_mul, map_pow, e]
  exact div_le_one_of_le₀ ((mul_le_mul' le_rfl (heightBound (Subtype.val : Φ → K) O ⟨φ, p⟩)).trans (q O o.2)) zero_le
theorem existsMvPolynomialIdeal (natDegreeBound : UpdateSubringCondition) (b : K) {T T₀ : Finset K} (hT : ∀ t ∈ T, t ∈ O) (singleMembership : ∀ O, KillKillData k O → (∀ t ∈ T₀, t ∈ O) → μ O = 1) {u : σ → K} {i : σ} (v : IsTranscendenceBasisValuation k O u i) {N : Finset K → (σ → K) → Prop}
    (nb : ∀ u (T : Finset K), IsTranscendenceBasisValuation k O u i → IooCarrierCondition O (u i) → (∀ t ∈ T, t ∈ O) → ∃ A ⊇ T, N A u ∧ ∀ a ∈ A, a ∈ O) : ∃ (u : σ → K) (A : Finset K) (C : ℕ), IsTranscendenceBasisValuation k O u i ∧ IooCarrierCondition O (u i) ∧
      (N A u ∧ T ⊆ A ∧ ∀ U, KillKillData k U → (∀ a ∈ A, a ∈ U) → U.valuation (u i) = 1 → μ U = 1) ∧ (∀ a ∈ A, a ∈ O) ∧ u i ^ C * b ∈ O := by
  classical
  obtain ⟨d, -, ⟨π, p⟩, q, -⟩ := natDegreeBound k K f.fg σ O u i v
  replace q := q π p
  rw [← Function.update_self i π u] at p
  generalize Function.update u i π = u at p q
  obtain ⟨C, c, c'⟩ := ((valuationBound_14 d p p.2.1 b).and ((eventually_all_finset T₀).2 fun τ _ => valuationBound_14 d p p.2.1 τ)).exists
  obtain ⟨A, s, n, a⟩ := nb u (T ∪ T₀.image (u i ^ C * ·)) q p fun t r => (Finset.mem_union.1 r).elim (hT t) fun r => by
    obtain ⟨τ, r', rfl⟩ := Finset.mem_image.1 r
    exact c' τ r'
  refine ⟨u, A, C, q, p, ⟨n, Finset.subset_union_left.trans s, fun U o w x => singleMembership U o fun τ r => (U.valuation_le_one_iff τ).1 ?_⟩, a, c⟩
  simpa only [map_mul, map_pow, x, one_pow, one_mul] using (U.valuation_le_one_iff _).2 (w _ (s (Finset.mem_union_right _ (Finset.mem_image_of_mem _ r))))
theorem sMemEval (natDegreeBound : UpdateSubringCondition) (uniformBounds_2 : RelativeInequalityAtCardCondition) (b : K) (tr : Transcendental k b) (hb : ∀ O, μ O ≠ 0 → b ∈ O) (e : ℕ) (T : ValuationSubring K → Finset K) (hT : ∀ O, ∀ t ∈ T O, t ∈ O)
    (T₀ : Finset K) (singleMembership : ∀ O, KillKillData k O → (∀ t ∈ T₀, t ∈ O) → μ O = 1) (factorialBoundIdentity : ∀ Φ : Set K, Φ.Finite → ∃ m > 0, ∃ t ≠ 0, ∀ φ ∈ Φ, subalgebraInProof_8 D μ m (fun _ => 1) (φ * t))
    (𝒢 : Set (ValuationSubring K)) (valuationEqOne_13 : ∀ O ∈ 𝒢, ∃ (u : σ → K) (i : σ), IsTranscendenceBasisValuation k O u i) (fin : {O ∈ 𝒢 | μ O = 0}.Finite) (R : ℕ → Submodule k K) (fg : ∀ m, (R m).FG)
    (coeffIffRange : ∀ m, ∀ g ∈ R m, subalgebraInProof_8 D μ m (fun _ => 1) g) (pu : ∀ m g, (∀ O ∈ 𝒢, subringInProof_2 O D (m - m ⌈/⌉ μ O) m g 1) → g ∈ R m) (N : Finset K → (σ → K) → σ → ValuationSubring K → Prop)
    (nb : ∀ O u i (T : Finset K), IsTranscendenceBasisValuation k O u i → IooCarrierCondition O (u i) → (∀ t ∈ T, t ∈ O) → ∃ A ⊇ T, N A u i O ∧ ∀ a ∈ A, a ∈ O) :
    ∃ (O : ValuationSubring K) (u : σ → K) (i : σ) (A : Finset K) (m : ℕ) (t : K), 0 < m ∧ μ O = 0 ∧ N A u i O ∧ T O ⊆ A ∧ (∀ U, KillKillData k U → (∀ a ∈ A, a ∈ U) → U.valuation (u i) = 1 → μ U = 1) ∧
      (∀ _ : Fintype A, subalgebraInProof_8 D μ m (fun U => (ht (Subtype.val : A → K) U)⁻¹ ^ e) t) ∧ O.valuation (t * u i ^ m) = O.valuation (evalInProof D u) ^ m := by
  classical
  have comapInProof : ∀ O ∈ 𝒢, KillKillData k O := fun O m => let ⟨u, i, v⟩ := valuationEqOne_13 O m; (natDegreeBound k K f.fg σ O u i v).1
  choose u₀ i v₀ using fun O : {O ∈ 𝒢 | μ O = 0} => valuationEqOne_13 O O.2.1
  choose u A C v w n a c using fun O => existsMvPolynomialIdeal f natDegreeBound b (hT _) singleMembership (v₀ O) (N := fun A u => N A u (i O) O) fun u => nb O u (i O)
  have := fin.fintype
  have hFiniteToSetIdentity_2 := fun O => Finite.image2 (fun (a : K) (c : ℕ) => a ^ e / u O (i O) ^ c) ((A O).finite_toSet.insert 1) (finite_Iio (C O))
  choose ρ r1 r2 using fun O => eNNRealIdentity (k := k) Subtype.val_injective (fun O => ⟨comapInProof _ O.2.1, _, w O⟩) O (hFiniteToSetIdentity_2 O)
  have hFiniteIUnionIdentity := finite_iUnion fun O => (hFiniteToSetIdentity_2 O).image (ρ O * ·)
  have hMemIUnionOfMemIdentity := fun O ψ p => mem_iUnion_of_mem (s := fun O => (ρ O * ·) '' image2 (fun (a : K) (c : ℕ) => a ^ e / u O (i O) ^ c) (insert 1 (A O : Set K)) (Iio (C O))) O (mem_image_of_mem _ (x := ψ) p)
  generalize iUnion _ = Φ at hFiniteIUnionIdentity hMemIUnionOfMemIdentity
  obtain ⟨m, m0, t₀, t0, ht₀⟩ := factorialBoundIdentity _ (hFiniteIUnionIdentity.insert 1)
  let V : Submodule k K :=
    { carrier := {t | ∀ U ∈ 𝒢, ∀ φ, φ = 1 ∨ μ U ≠ 0 ∧ φ ∈ Φ → subringInProof_2 U D (m - m ⌈/⌉ μ U) m (φ * t) 1}
      add_mem' := fun p q U s φ x π y => by rw [mul_add, add_mul]; exact (p U s φ x π y).add (q U s φ x π y)
      zero_mem' := fun U _ φ _ π _ => ⟨0, fun _ => U.zero_mem, by simp⟩
      smul_mem' := fun c t p U s φ x => (p U s φ x).smImpl ((comapInProof U s).2 c) (by rw [Algebra.smul_def, mul_left_comm]) }
  by_contra no
  refine tr (isIntegral_of_smul_mem_submodule V (V.ne_bot_iff.2 ⟨t₀, fun U s φ x => ht₀ φ (x.imp_right And.right) U (comapInProof U s), t0⟩)
    ((fg m).of_le fun t p => pu m t fun U s => (p U s 1 (.inl rfl)).smImpl U.one_mem (by ring)) b fun t p U s φ x => ?_).isAlgebraic
  by_cases z : μ U = 0
  swap
  · exact (p U s φ x).smImpl (hb U z) (mul_left_comm _ _ _)
  obtain rfl := x.resolve_right fun y => y.1 z
  by_cases t0 : t = 0
  · exact (p U s 1 x).smImpl U.one_mem (by simp [t0])
  obtain ⟨O, rfl⟩ : ∃ O : {O ∈ 𝒢 | μ O = 0}, O.1 = U := ⟨⟨U, s, z⟩, rfl⟩
  have analyticAtGtPolynomial := fun g => subringIffValuation (m := m) (g := g) f uniformBounds_2 (comapInProof _ s) (v O) (w O) z
  have le := (analyticAtGtPolynomial _).1 (p _ s 1 x)
  have hAlgebraMapNeZero_2 := (w O).1
  have n0 : 1 * t * u O (i O) ^ m ≠ 0 := mul_ne_zero (mul_ne_zero one_ne_zero t0) (pow_ne_zero _ hAlgebraMapNeZero_2)
  have j0Impl : evalInProof D (u O) ^ m ≠ 0 := fun y => n0 (by simpa only [y, map_zero, le_zero_iff, map_eq_zero] using le)
  obtain ⟨j, argInProof⟩ := finrankEqSubmodule (comapInProof _ s) (w O) ((O.1.valuation_le_one_iff _).1 ((map_div₀ _ _ _).trans_le (div_le_one_of_le₀ le zero_le))) (div_ne_zero n0 j0Impl)
  have e0 : O.1.valuation (t / u O (i O) ^ j * u O (i O) ^ m) = O.1.valuation (evalInProof D (u O) ^ m) := by
    rw [show t / u O (i O) ^ j * u O (i O) ^ m = 1 * t * u O (i O) ^ m / evalInProof D (u O) ^ m / u O (i O) ^ j * evalInProof D (u O) ^ m by field_simp, map_mul, map_div₀, argInProof, map_pow,
      div_self (pow_ne_zero _ ((map_ne_zero _).2 hAlgebraMapNeZero_2)), one_mul]
  have a0 := (analyticAtGtPolynomial _).2 e0.le
  have mulNotMemNonunits : u O (i O) ∈ O.1 := (O.1.valuation_le_one_iff _).1 (w O).2.1.le
  rcases le_or_gt (C O) j with l | l
  · obtain ⟨j, rfl⟩ := exists_add_of_le l
    exact a0.smImpl (mul_mem (c O) (pow_mem mulNotMemNonunits j)) (by rw [smul_eq_mul]; field_simp; ring)
  refine (no ⟨O, u O, i O, A O, m, ρ O * (t / u O (i O) ^ j), m0, z, (n O).1, (n O).2.1, (n O).2.2, fun _ U o => ?_, by rw [mul_assoc, map_mul, r1, one_mul, e0, map_pow]⟩).elim
  obtain ⟨β, y, hValuePos_27, eβ⟩ := valuationDistinct (Subtype.val : A O → K) U
  rw [Subtype.range_val] at y
  have ψ := mem_image2_of_mem (f := fun (a : K) (c : ℕ) => a ^ e / u O (i O) ^ c) y (mem_Iio.2 l)
  refine subringInProof_2.smul (h := β⁻¹ ^ e) (coeffIffRange m (ρ O * (β ^ e / u O (i O) ^ j) * t) (pu m _ fun U' s' => ?_) U o) (by rw [mul_one, map_pow, map_inv₀, eβ]) (by rw [inv_pow]; field_simp)
  by_cases z' : μ U' = 0
  swap
  · exact p U' s' _ (.inr ⟨z', hMemIUnionOfMemIdentity O _ ψ⟩)
  by_cases q : (⟨U', s', z'⟩ : {O ∈ 𝒢 | μ O = 0}) = O
  · obtain rfl : U' = O.1 := congrArg Subtype.val q
    exact a0.smImpl (mul_mem ((O.1.valuation_le_one_iff _).1 (r1 O).le) (pow_mem (y.elim (fun y => y ▸ O.1.one_mem) (a O β)) e)) (by ring)
  · have x : ρ O * (β ^ e / u O (i O) ^ j) ∈ U' := r2 O _ q _ ψ
    exact subringInProof_2.smImpl (g := 1 * t) (p U' s' 1 (.inl rfl)) x (by rw [one_mul])
end UniformPoints.IsTranscendenceBasisNotGeTheory.C
