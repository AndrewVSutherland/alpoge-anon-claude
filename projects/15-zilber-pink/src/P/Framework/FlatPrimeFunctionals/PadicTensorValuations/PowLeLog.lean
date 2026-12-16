module

public import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.TypePerm

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TypeCardLeCardOfSurjOnTheory

section setoidMembership
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
  {T : (∀ v, X v) → ℚ}

theorem logNonneg_9 (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : 0 ≤ logInProof_26 T v :=
  Real.log_natCast_nonneg _

theorem logLeC_3 (h0 : T ≠ 0) {v : Bool ⊕ E} {α : Type} (S : Finset α) (f : α → X v)
    (h : ∀ x, T x ≠ 0 → ∃ a ∈ S, f a = x v) {c : ℝ} (hc : #S ≤ Real.exp c) :
    logInProof_26 T v ≤ c := by
  classical
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine (Real.log_le_iff_le_exp (Nat.cast_pos.2 (card_pos.2 ⟨x v, ?_⟩))).2
    ((Nat.cast_le.2 (card_le_card_of_surjOn f fun a ha => ?_)).trans hc)
  · exact mem_filter.2 ⟨mem_univ _, x, hx, rfl⟩
  · obtain ⟨-, y, hy, rfl⟩ := mem_filter.1 (mem_coe.1 ha)
    exact h y hy

end setoidMembership

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset BinaryIndex} {E : Finset ℝ} {j n : ℕ}
  {s : FilteredColumnSystem BinaryIndex ρ κ} {τ : MoveCarrier E → κ ⊕ ρ → ℕ}

theorem expIdentity_110 (A : Type) [Fintype A] [Nonempty A] (n : ℕ) :
    (Fintype.card (Fin n → A) : ℝ) = Real.exp (n * Real.log (Fintype.card A)) := by
  rw [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.2 Fintype.card_pos)]
  simp [Fintype.card_fun]

theorem cMFieldProperties_9 (hn : 0 < n) (h : moveCarrier s I E j n τ ≠ 0) :
    Nonempty ρ ∧ Nonempty κ ∧ Nonempty (UniformDyadicSample I j) := by
  obtain ⟨r, i, ω, -⟩ := existsCMFieldProperties h
  exact ⟨⟨r ⟨0, hn⟩⟩, ⟨i ⟨0, hn⟩⟩, ⟨ω ⟨0, hn⟩⟩⟩

theorem logBound_179 (hn : 0 < n) (h : moveCarrier s I E j n τ ≠ 0) :
    logInProof_26 (moveCarrier s I E j n τ) (.inl false) ≤ n * submoduleRatFunc I j + n * Real.log (Fintype.card κ) := by
  obtain ⟨-, hκ, hW⟩ := cMFieldProperties_9 hn h
  refine logLeC_3 h (univ : Finset ((Fin n → UniformDyadicSample I j) × (Fin n → κ)))
    (fun p k => (.inl (p.2 k), (p.1 k).lab ⊥)) (fun x hx => ?_) (le_of_eq ?_)
  · obtain ⟨r, i, ω, -, rfl⟩ := evalIdentityIdentity_5 hx
    exact ⟨(ω, i), mem_univ _, rfl⟩
  · rw [submoduleRatFunc, card_univ, Fintype.card_prod, Nat.cast_mul, expIdentity_110, expIdentity_110,
      Real.exp_add]

private theorem logLeAdd_17 (hn : 0 < n) (h : moveCarrier s I E j n τ ≠ 0)
    (W : Finset (Fin n → ρ)) (hW : ∀ r, logLeFinrank (fun a => a) r = inlInr_15 τ → r ∈ W) {c : ℝ}
    (hc : #W ≤ Real.exp c) :
    logInProof_26 (moveCarrier s I E j n τ) (.inl true) ≤ n * submoduleRatFunc I j + c := by
  obtain ⟨-, -, hω⟩ := cMFieldProperties_9 hn h
  refine logLeC_3 h ((univ : Finset (Fin n → UniformDyadicSample I j)) ×ˢ W)
    (fun p k => (.inr (p.2 k), (p.1 k).lab ⊥)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, hr, rfl⟩ := evalIdentityIdentity_5 hx
    exact ⟨(ω, r), mem_product.2 ⟨mem_univ _, hW r hr.row⟩, rfl⟩
  · rw [card_product, card_univ, Nat.cast_mul, expIdentity_110, Real.exp_add]
    exact mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le

theorem logLeNegMulLog (hn : 0 < n) (h : moveCarrier s I E j n τ ≠ 0) :
    logInProof_26 (moveCarrier s I E j n τ) (.inl true) ≤
      n * submoduleRatFunc I j + n * ∑ r, Real.negMulLog (inlInr_15 τ r / n) :=
  logLeAdd_17 hn h {u | logLeFinrank (fun a => a) u = inlInr_15 τ}
    (fun r hr => mem_filter.2 ⟨mem_univ r, hr⟩)
    (expBound_59 hn _ _ fun u hu => (mem_filter.1 hu).2)

theorem logBound_189 (hn : 0 < n) (h : moveCarrier s I E j n τ ≠ 0) :
    logInProof_26 (moveCarrier s I E j n τ) (.inl true) ≤ n * submoduleRatFunc I j + n * Real.log (Fintype.card ρ) := by
  obtain ⟨hρ, -, -⟩ := cMFieldProperties_9 hn h
  exact logLeAdd_17 hn h univ (fun r _ => mem_univ r)
    (le_of_eq (by rw [card_univ, expIdentity_110]))

theorem mulLeLog_5 (h : moveCarrier s I E j n τ ≠ 0) :
    n * submoduleRatFunc I j ≤ logInProof_26 (moveCarrier s I E j n τ) (.inl true) := by
  classical
  obtain ⟨r, i, -, hr⟩ := existsCMFieldProperties h
  rw [logInProof_26, filter_congr_decidable]
  refine Eq.trans_le ?_ (logBound_125 (card_le_card_of_injOn (s := univ)
    (fun ω => evalIdentity_2 s E r i ω (.inl true))
    (fun ω _ => mem_coe.2 (mem_filter.2 ⟨mem_univ _, _, hr.evalIdentityNeZero_6 ω, rfl⟩))
    fun ω _ ω' _ e => (rIdentity e).2))
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, submoduleRatFunc]

theorem logBound_136 (hn : 0 < n) (h : moveCarrier s I E j n τ ≠ 0) (e : E) :
    logInProof_26 (moveCarrier s I E j n τ) (.inr e) ≤
      n * Real.log (Fintype.card κ) + ∑ c, inlInr_17 τ c * logUniv_2 (s.x c e) I j := by
  obtain ⟨-, hκ, hω⟩ := cMFieldProperties_9 hn h
  simp only [mul_comm (inlInr_17 τ _ : ℝ)]
  refine logLeC_3 h (({i | logLeFinrank (fun a => a) i = inlInr_17 τ} : Finset (Fin n → κ)).sigma
    fun i => Fintype.piFinset fun k => univ.image (UniformDyadicSample.lab (s.x (i k) e)))
    (fun p k => (.inl (p.1 k), p.2 k)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, hr, rfl⟩ := evalIdentityIdentity_5 hx
    exact ⟨⟨i, _⟩, mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, hr.scalarColumnImage⟩,
      Fintype.mem_piFinset.2 fun k => mem_image_of_mem _ (mem_univ (ω k))⟩, rfl⟩
  rw [card_sigma, Nat.cast_sum, Real.exp_add]
  refine (sum_le_card_nsmul _ _ (Real.exp (∑ c, logUniv_2 (s.x c e) I j * inlInr_17 τ c))
    fun i hi => le_of_eq ?_).trans ?_
  · rw [Fintype.card_piFinset, Nat.cast_prod, ← (mem_filter.1 hi).2, ← sumIdentity_28,
      Real.exp_sum]
    exact prod_congr rfl fun k _ =>
      (Real.exp_log (Nat.cast_pos.2 (univ_nonempty.image _).card_pos)).symm
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    ((Nat.cast_le.2 (card_le_univ _)).trans (expIdentity_110 κ n).le) (Real.exp_pos _).le

theorem powIdentity_43 (j : ℕ) : derivMemW j ^ 2 = 2 / 2 ^ j :=
  Real.sq_sqrt (by positivity)

theorem powBoundInProof_307 (j : ℕ) : derivMemW j ^ 2 ≤ 2 :=
  (powIdentity_43 j).trans_le (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))

theorem expBound_2 (j : ℕ) : derivMemW j ≤ 2 := by
  nlinarith [powBoundInProof_307 j, valuePos_10 j]

theorem powLeLog_6 (I : Finset BinaryIndex) (j : ℕ) :
    submoduleRatFunc I j * derivMemW j ^ 2 ≤ 2 * Real.log (Fintype.card (MatrixAckData I)) := by
  have := logBound_125 (Fintype.card_le_of_injective
    (Subtype.val : UniformDyadicSample I j → Fin (2 ^ j) → MatrixAckData I) Subtype.val_injective)
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at this
  push_cast at this
  rw [powIdentity_43, mul_div_left_comm, submoduleRatFunc]
  gcongr
  rw [div_le_iff₀ (by positivity)]
  exact this.trans_eq (mul_comm _ _)

end ArithmeticProofFramework.FlatRealization.TypeCardLeCardOfSurjOnTheory
