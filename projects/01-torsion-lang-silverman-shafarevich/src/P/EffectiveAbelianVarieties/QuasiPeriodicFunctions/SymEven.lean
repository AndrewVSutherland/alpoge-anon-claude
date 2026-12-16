import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SymIsRat

namespace ChartsAndUniformization

open Complex ThetaCharacteristics ThetaCharacteristics.K
namespace AddMulEmodSelfLeftNatCastModTheory

open SpanBoundArithmeticActionCondition Matrix
section
variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ} {F : V n → ℂ} {m : ℕ}

noncomputable def Q (m : ℕ) (β : V n) (F : V n → ℂ) : V n → ℂ :=
  ∑ c : toLexInProof n m, ex (-2 * sym β (weierstrassPIdentity (up c))) • S (up c) F

theorem mapsToIdentity (hm : Even m) (hl : ∀ l, algebraicIndependentEqZero 1 ((m : ℝ) • weierstrassPIdentity l) F = F) {β : V n}
    {u : (n → ℤ) × (n → ℤ)} (hu : (m : ℝ) • β = weierstrassPIdentity u) (c c' : (n → ℤ) × (n → ℤ)) :
    ex (-2 * sym β (weierstrassPIdentity (c + (m : ℤ) • c'))) • S (c + (m : ℤ) • c') F =
      ex (-2 * sym β (weierstrassPIdentity c)) • S c F := by
  rw [addIdentity_413 hm hl]
  congr 1
  refine mulOneMulRightCancelEq (-(u.1 ⬝ᵥ c'.2 - u.2 ⬝ᵥ c'.1)) ?_
  rw [addIdentity_8, symEq, symIdentity_7, symIdentity_3, ← symIdentity, Int.cast_natCast, hu,
    symEqSub]
  push_cast
  ring

theorem arrIdentityIdentity_3 [NeZero m] (h : subringMvPolynomial Ω) (hm : Even m) (hF : OpensDifferentiableAtToMulData Ω 1 F)
    (hl : ∀ l, algebraicIndependentEqZero 1 ((m : ℝ) • weierstrassPIdentity l) F = F) {β : V n} {u : (n → ℤ) × (n → ℤ)}
    (hu : (m : ℝ) • β = weierstrassPIdentity u) : ∃ c : ℂ, Q m β F = c • algebraicIndependentEqZero 1 β (intermediateFieldInProof Ω) := by
  have h₁ : OpensDifferentiableAtToMulData Ω 1 (Q m β F) := Finset.sum_induction _ _ (fun _ _ => OpensDifferentiableAtToMulData.add)
    (by simpa using hF.smul 0) fun c _ => ((hF.algebraicIndependentEqZero h _).smul _).smul _
  have h₂ : ∀ l, algebraicIndependentEqZero 1 (weierstrassPIdentity l) (Q m β F) =
      ex (l.1 ⬝ᵥ l.2 : ℤ) • ex (2 * sym β (weierstrassPIdentity l)) • Q m β F := by
    intro l
    rw [Q, sumIdentity_44, ← infinitePlaceIdentity (fun c => ex (-2 * sym β (weierstrassPIdentity c)) • S c F) (mapsToIdentity hm hl hu) l,
      Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [symEq_3, addIdentity_329, smul_comm, smul_smul (ex (2 * _)), ← addEqMul, addIdentity_8, symIdentity_7]
    congr 3
    push_cast
    ring
  obtain ⟨c, hc⟩ := h.isomorphicImpl (h₁.algebraicIndependentEqZero h (-β)) fun l => by
    have e := congrArg (algebraicIndependentEqZero 1 (-β)) (h₂ l)
    rw [symIdentity_6, symEq_3, symEq_3, mulEqPow, smul_comm, ← inv_smul_eq_iff₀ (valueNeZero _)] at e
    rw [← e, symIdentity_6, add_comm, smul_smul, symIdentity_4 (weierstrassPIdentity l), symIdentity_10]
    congr 1
    rw [eq_inv_mul_iff_mul_eq₀ (valueNeZero _), ← addEqMul]
    congr 1
    push_cast
    ring
  refine ⟨c, ?_⟩
  rw [← symEq_3, ← hc, symIdentity_6, symIdentity_10, symEqZero_2, add_neg_cancel, depEqAlgHom]
  simp [oneIdentity]

omit [Fintype n] [DecidableEq n] in
theorem injectiveInProof_147 : Function.Injective (weierstrassPIdentity (n := n)) := fun _ _ e =>
  Prod.ext (funext fun i => Int.cast_injective (congrFun (congrArg Prod.fst e) i))
    (funext fun i => Int.cast_injective (congrFun (congrArg Prod.snd e) i))

omit [Fintype n] [DecidableEq n] in
theorem injectiveInProof_26 {c c' : toLexInProof n m} {l : (n → ℤ) × (n → ℤ)} (e : up c = up c' + (m : ℤ) • l) :
    c = c' := by
  have k : ∀ (x y : Fin m) (z : ℤ), ((x : ℕ) : ℤ) = (y : ℕ) + m * z → x = y := fun x y z e => by
    have := congrArg (· % (m : ℤ)) e
    simp only [Int.add_mul_emod_self_left, ← Int.natCast_mod, Nat.mod_eq_of_lt x.2,
      Nat.mod_eq_of_lt y.2, Nat.cast_inj] at this
    exact Fin.ext this
  exact Prod.ext (funext fun i => k _ _ _ (congrFun (congrArg Prod.fst e) i))
    (funext fun i => k _ _ _ (congrFun (congrArg Prod.snd e) i))

end

end AddMulEmodSelfLeftNatCastModTheory

variable {κ N : ℕ} {σ : RingAut ℂ} {τ : ℂ}
end ChartsAndUniformization
