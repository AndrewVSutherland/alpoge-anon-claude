import P.EffectiveAbelianVarieties.RiemannForms.MatrixZModCarrier
import P.EffectiveAbelianVarieties.RiemannForms.Factorial4

namespace ExplicitAbelianVarieties

open Matrix

section
variable {κ G : Type} [Fintype κ] [DecidableEq κ] [Group G] {j : Matrix κ κ ℝ}

private def subringMatrix_13 (α : G →* RingAut (subringMatrix j)) : Subring (Matrix κ κ ℤ) :=
  (⨅ s, RingHom.eqLocus (α s).toRingHom (RingHom.id _)).map (subringMatrix j).subtype

private theorem subringMatrixIff_2 {α : G →* RingAut (subringMatrix j)} {a : Matrix κ κ ℤ} :
    a ∈ subringMatrix_13 α ↔ ∃ h : a ∈ subringMatrix j, ∀ s, α s ⟨a, h⟩ = ⟨a, h⟩ := by
  simp [subringMatrix_13, Subring.mem_iInf, RingHom.mem_eqLocus]

private theorem isIntegralDistinct_2 [Fintype G] (α : G →* RingAut (subringMatrix j)) {d : ℕ} (dual : MatrixTraceCondition_2 j d)
    (trace : ∀ s a, (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace) (φ : subringMatrix_13 α →+ ℤ) :
    ∃ b : subringMatrix_13 α, ∀ a : subringMatrix_13 α, (a * b : Matrix κ κ ℤ).trace = (Fintype.card G ^ 2 * d : ℕ) * φ a := by
  have mem (a : subringMatrix j) : ((∑ s, α s a : subringMatrix j) : Matrix κ κ ℤ) ∈ subringMatrix_13 α :=
    subringMatrixIff_2.2 ⟨(∑ s, α s a).2, fun u => by
      change α u (∑ s, α s a) = ∑ s, α s a
      rw [map_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun s => by simp⟩
  let T : subringMatrix j →+ subringMatrix_13 α := .mk' (fun a => ⟨_, mem a⟩) fun a b => by
    ext1
    simp [Finset.sum_add_distrib]
  obtain ⟨b, hb⟩ := dual (φ.comp T)
  refine ⟨T b, fun a => ?_⟩
  obtain ⟨ha, fix⟩ := subringMatrixIff_2.1 a.2
  have one : T ⟨a, ha⟩ = Fintype.card G • a := by
    ext1
    simp [T, fix]
  have two (s : G) : ((a : Matrix κ κ ℤ) * (α s b : Matrix κ κ ℤ)).trace = d * (Fintype.card G * φ a) := by
    have := trace s (⟨a, ha⟩ * b)
    rw [map_mul, fix, Subring.coe_mul, Subring.coe_mul, hb, AddMonoidHom.comp_apply, one, map_nsmul] at this
    simpa using this
  change ((a : Matrix κ κ ℤ) * ((∑ s, α s b : subringMatrix j) : Matrix κ κ ℤ)).trace = _
  rw [AddSubmonoidClass.coe_finsetSum, Finset.mul_sum, trace_sum]
  simp only [two]
  simp
  ring

end

def factorialInProof_98 (t : ℕ) : ℕ := factorialInProof_94 (t + ((16 ^ t) ^ t) ^ 2 * t.factorial)

theorem computableFactorial_11 : Computable factorialInProof_98 :=
  computableFactorial_14.comp (g := fun t : ℕ => t + ((16 ^ t) ^ t) ^ 2 * t.factorial) (by fun_prop)

theorem matrixZModCarrier_3 : ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
    (j : Matrix κ κ ℝ) (ρ : G →* Matrix κ κ ZModCarrier) (χ : G →* ZModCarrier) (E E' : Matrix κ κ ℤ) (t : ℕ),
    Fintype.card κ ≤ t → MatrixTraceCondition_2 j t.factorial → MatrixAlternatingPosDefComplexData j E t.factorial → MatrixAlternatingPosDefComplexData j E' t.factorial →
    (∀ s, ComplexCondition (ρ s) (χ s) E E) → (∀ s, ComplexCondition (ρ s) (χ s) E' E') →
    (∀ s a, ComplexCondition_2 j j a → ∃ a', ComplexCondition_2 j j a' ∧ ComplexCondition_3 (ρ s) (ρ s) a a') →
    ∃ u, IsUnit u ∧ ComplexCondition_2 j j u ∧ (∀ s, ComplexCondition_3 (ρ s) (ρ s) u u) ∧
      (jᵀ * (factorialInProof_98 t • E - uᵀ * E' * u).map ((↑) : ℤ → ℝ)).PosSemidef := by
  intro κ G _ _ _ j ρ χ E E' t hκ dual mNePolynomial evalGt_14 conj conj' lin
  obtain ⟨α, hα⟩ := matrixIdentity_200 lin
  have trace (s a) : (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace := by
    refine sub_eq_zero.1 (zero_dvd_iff.1 (ZModCarrier.mulIdentity_10 (Dvd.intro 0 ?_)))
    have t (X : Matrix κ κ ℤ) : ((X.trace : ℤ) : ZModCarrier) = (X.map (↑)).trace := by simp [Matrix.trace]
    rw [Int.cast_sub, t, t, hα, trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul, sub_self, mul_zero]
  have adjoint {F} (hF : ∀ s, ComplexCondition (ρ s) (χ s) F F) (s) (a b : subringMatrix j)
      (e : F * b = (a : Matrix κ κ ℤ)ᵀ * E) : F * α s b = (α s a : Matrix κ κ ℤ)ᵀ * E := ZModCarrier.injectiveRingHom (by
    rw [zModCarrier, zModCarrier, transpose_map, hα, hα, iffCancelMulAssoc.1 (hF s),
      iffCancelMulAssoc.1 (conj s), ← mulIdentity_195, ← mulIdentity_193, ← transpose_map,
      ← zModCarrier, ← zModCarrier, e])
  let π : ZModCarrier →+* ZMod 16 := Pi.evalRingHom (fun N : ℕ+ => ZMod N) 16
  let φ := (π.mapMatrix.toMonoidHom.comp ρ).toHomUnits
  have ker {s} (hs : s ∈ φ.ker) : π.mapMatrix (ρ s) = 1 := congrArg Units.val hs
  have one (u) (hu : u ∈ φ.ker) : α u = 1 :=
    mNePolynomial.oneIdentity_40 t.factorial_ne_zero (trace u) (adjoint conj u) fun a => by
      have := congrArg π.mapMatrix (hα u a)
      rw [map_mul, map_mul, ker hu, ker (inv_mem hu), one_mul, mul_one] at this
      exact this.symm
  have inj := Units.val_injective.comp (QuotientGroup.kerLift_injective φ)
  let _ := Fintype.ofInjective _ inj
  have card : Fintype.card (G ⧸ φ.ker) ≤ (16 ^ t) ^ t := (Fintype.card_le_of_injective _ inj).trans (by
    rw [← Fintype.card_congr of, Fintype.card_fun, Fintype.card_fun, ZMod.card]
    exact (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hκ) _).trans
      (Nat.pow_le_pow_right (by positivity) hκ))
  have d := Nat.factorial_dvd_factorial (le_self_add (a := t) (b := ((16 ^ t) ^ t) ^ 2 * t.factorial))
  let β := QuotientGroup.lift _ α one
  have closed {F} (morGt_2 : MatrixAlternatingPosDefComplexData j F t.factorial) (hF : ∀ s, ComplexCondition (ρ s) (χ s) F F) :
      ∀ a ∈ subringMatrix_13 β, ∀ b, F * b = aᵀ * E → b ∈ subringMatrix_13 β := fun a ha b e => by
    obtain ⟨ha, fix⟩ := subringMatrixIff_2.1 ha
    refine subringMatrixIff_2.2 ⟨morGt_2.bMembership_2 mNePolynomial ha e, ?_⟩
    rintro ⟨s⟩
    have := adjoint hF s ⟨a, ha⟩ ⟨b, morGt_2.bMembership_2 mNePolynomial ha e⟩ e
    rw [show α s ⟨a, ha⟩ = ⟨a, ha⟩ from fix s, ← e] at this
    obtain ⟨D, hD⟩ := morGt_2.exponent
    have q := congrArg (D * ·) this
    simp only [← mul_assoc, hD, smul_mul_assoc, one_mul] at q
    exact Subtype.ext (Matrix.ext fun x y => nsmul_right_injective t.factorial_ne_zero (congrFun₂ q x y))
  obtain ⟨u, hu, unit, pos⟩ := matrixSubring_8 κ j (subringMatrix_13 β) E E' _ (hκ.trans le_self_add)
    (fun a ha => (subringMatrixIff_2.1 ha).1)
    (mNePolynomial.actionInProof d) (evalGt_14.actionInProof d) (closed mNePolynomial conj) (closed evalGt_14 conj') fun ψ => by
      obtain ⟨m, hm⟩ : Fintype.card (G ⧸ φ.ker) ^ 2 * t.factorial ∣
          (t + ((16 ^ t) ^ t) ^ 2 * t.factorial).factorial :=
        Nat.dvd_factorial (Nat.mul_pos (pow_pos Fintype.card_pos _) t.factorial_pos)
          (le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left card _)))
      refine (isIntegralDistinct_2 β dual (by rintro ⟨s⟩; exact trace s) (m • ψ)).imp fun b e a => (e a).trans ?_
      simp [hm, mul_assoc]
  obtain ⟨hu, fix⟩ := subringMatrixIff_2.1 hu
  refine ⟨u, unit, iffSubringMemComap.2 hu, fun s => ?_, pos⟩
  have := hα s ⟨u, hu⟩
  rw [show α s ⟨u, hu⟩ = ⟨u, hu⟩ from fix s] at this
  rw [ComplexCondition_3]
  conv_rhs => rw [show u.map ((↑) : ℤ → ZModCarrier) = _ from this, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]

end ExplicitAbelianVarieties
