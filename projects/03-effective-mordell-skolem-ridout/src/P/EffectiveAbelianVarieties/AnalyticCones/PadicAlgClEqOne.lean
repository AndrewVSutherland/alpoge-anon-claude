import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.ExistsDotProduct
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SmulSndSmulFst
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.MatrixGtEval
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.ComputablePredComputable
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.IsOpenEmbeddingAway

namespace subgroupInProof_3

open AlgebraicNumberSetting ChartsAndUniformization ThetaCharacteristics.K Matrix AddSubAssocZsmulOneTheory
set_option linter.unusedSectionVars false
section
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {r l : ℕ} {E : ℚ → k} {θ : ZmultiplesCarrier n → k}
  {L : AddSubgroup (ZmultiplesCarrier n)} {R : Finset (ZmultiplesCarrier n)}

theorem oneIdentity_296 (h : EvenSubmoduleCardZmultiplesData r E θ) : E 0 = 1 := by simpa [h.add, h.one] using (h.add 1 0).symm

theorem mulEqPow_62 (h : EvenSubmoduleCardZmultiplesData r E θ) (m : ℕ) (t : ℚ) : E (m * t) = E t ^ m := by
  induction m with
  | zero => simpa using oneIdentity_296 h
  | succ m ih => rw [Nat.cast_succ, add_one_mul, h.add, ih, pow_succ]

theorem mulEqOne_87 (h : EvenSubmoduleCardZmultiplesData r E θ) (z : ℤ) : E (2 * z) = 1 := by
  have e : ∀ m : ℕ, E (2 * m) = 1 := fun m => by
    have := mulEqPow_62 h (2 * m) 1
    rw [h.one, pow_mul] at this
    simpa using this
  obtain ⟨m, rfl | rfl⟩ := z.eq_nat_or_neg
  · exact e m
  · have := h.add (2 * (-m : ℤ)) (2 * m)
    rw [e, mul_one] at this
    rw [← this, ← oneIdentity_296 h]
    congr 1
    push_cast
    ring

theorem ringHomOneNeZeroGt (h : EvenSubmoduleCardZmultiplesData r E θ) {k' : Type} [Field k'] (g : k →+* k') :
    EvenSubmoduleCardZmultiplesData r (fun t => g (E t)) fun a => g (θ a) :=
  EvenSubmoduleCardZmultiplesData.keyMvPolynomial (f := RingHom.id k) (fun _ _ e => e) g one_ne_zero (by simpa using h)

theorem powIdentity_527 (m : ℕ) (x : ZmultiplesCarrier n) : (m • x).1 ⬝ᵥ (m • x).2 = m ^ 2 * (x.1 ⬝ᵥ x.2) := by
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  ring

theorem aIdentity_19 {m : ℕ} (hm : m ≠ 0) (a : ZmultiplesCarrier n) : ∃ b, a = m • b := ⟨(m : ℚ)⁻¹ • a, by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 hm)]⟩

theorem addIdentity_110 (h : EvenSubmoduleCardZmultiplesData r E θ) {U : ZmultiplesCarrier n →ₗ[ℚ] ZmultiplesCarrier n} {m : ℕ} (hm : m ≠ 0)
    (hU : ∀ a, (2 * m ^ 2) • a ∈ submoduleInProof_19 n → U a - a ∈ submoduleInProof_19 n) {a : ZmultiplesCarrier n} (ha : m • a ∈ submoduleInProof_19 n) :
    ∃ y ∈ submoduleInProof_19 n, U a = a + y ∧ E (y.1 ⬝ᵥ y.2 + subIsSymm a y) = 1 := by
  obtain ⟨b, rfl⟩ := aIdentity_19 (m := 2 * m) (by positivity) a
  have hμ := hU b (by rwa [smul_smul, show m * (2 * m) = 2 * m ^ 2 by ring] at ha)
  obtain ⟨s, t, e1, e2⟩ := PadicAlgClRingAutTheory.existsDotProduct ha hμ
  refine ⟨_, nsmul_mem hμ (2 * m), by rw [smul_sub, add_sub_cancel, map_nsmul], ?_⟩
  generalize (2 * m) • b = a at e1
  rw [← mulEqOne_87 h (2 * m ^ 2 * t + s), powIdentity_527, e2]
  congr 1
  simp only [smulSndEq, map_nsmul, LinearMap.smul_apply] at e1 ⊢
  simp only [nsmul_eq_mul] at e1 ⊢
  push_cast
  linear_combination 2 * e1

end

theorem padicAlgClEqOne {p D : ℕ} [Fact p.Prime] (h : ¬ p ∣ D) : ‖(D : PadicAlgCl p)‖ = 1 :=
  le_antisymm (IsUltrametricDist.norm_natCast_le_one _ D) (not_lt.1 fun l => h (PadicAlgClNormedFieldTheory.padicAlgClIff.1 l))

end subgroupInProof_3
