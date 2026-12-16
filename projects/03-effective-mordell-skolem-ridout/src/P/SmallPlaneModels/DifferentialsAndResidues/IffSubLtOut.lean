module
public import P.SmallPlaneModels.DifferentialsAndResidues.PolynomialIdentity

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V IntermediateField
open scoped WithZero

namespace FunctionFieldDifferentials

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F]

variable (p : ℕ) [Fact p.Prime] [CharP F p] {x : F}

omit [IsAlgClosed k] [submoduleInProof_4 k F] [Fact p.Prime] in
private theorem powEqZero_3 (D : Derivation k F F) (c : F) : D (c ^ p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

omit [IsAlgClosed k] [submoduleInProof_4 k F] [Algebra k F] in
private theorem powEqN_2 (n : ℕ) : (n : F) ^ p = n := by
  have h := map_natCast (frobenius F p) n
  rwa [frobenius_def] at h

omit [Fact p.Prime] in
private theorem powIdentity_284 (hx : CoeffSubfieldCondition k x) (c : F) (n : ℕ) :
    derivationRatFunc k x (c ^ p * x ^ n) = c ^ p * ((n : F) * x ^ (n - 1)) := by
  rw [Derivation.leibniz, powEqZero_3 p (derivationRatFunc k x) c, Derivation.leibniz_pow,
    oneIdentity_3 hx]
  simp [smul_eq_mul, nsmul_eq_mul]

private theorem subLtIdentity (hx : CoeffSubfieldCondition k x) {h : F} (c : Fin p → F)
    (hc : h = ∑ i : Fin p, c i ^ p * x ^ (i : ℕ)) :
    subLtOut p x h = c ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩ := by
  have hu := sumIdentity_45 p hx h
  unfold subLtOut subLt
  simp only [hu, ↓reduceDIte]
  rw [hu.unique hu.exists.choose_spec hc]

private theorem valueEqZero_575 (hx : CoeffSubfieldCondition k x) : subLtOut p x 0 = 0 := by
  have h := addIdentity_131 p hx 0 0
  rw [add_zero] at h
  exact (left_eq_add.mp h)

private theorem sumIdentity_343 (hx : CoeffSubfieldCondition k x) {ι : Type} (s : Finset ι) (f : ι → F) :
    subLtOut p x (∑ i ∈ s, f i) = ∑ i ∈ s, subLtOut p x (f i) :=
  map_sum (AddMonoidHom.mk' (subLtOut p x) (addIdentity_131 p hx)) f s

private theorem mulIdentity_687 (hx : CoeffSubfieldCondition k x) (n : ℕ) (h : F) :
    subLtOut p x (n * h) = n * subLtOut p x h := by
  conv_lhs => rw [← powEqN_2 p n]
  exact powEqMul_16 p hx _ h

private theorem powEqZero_22 (hx : CoeffSubfieldCondition k x) {m : ℕ} (hm : m < p - 1) :
    subLtOut p x (x ^ m) = 0 := by
  have hmp : m < p := by omega
  rw [subLtIdentity p hx (fun i => if (i : ℕ) = m then 1 else 0)]
  · simp only [ite_eq_right_iff, one_ne_zero, imp_false]
    omega
  · rw [Finset.sum_eq_single ⟨m, hmp⟩]
    · simp
    · intro b _ hb
      have : (b : ℕ) ≠ m := fun h => hb (Fin.ext h)
      simp [this, (Fact.out : p.Prime).ne_zero]
    · simp

theorem valueEqZero_432 (hx : CoeffSubfieldCondition k x) (u : F) : subLtOut p x (derivationRatFunc k x u) = 0 := by
  obtain ⟨c, hc, -⟩ := sumIdentity_45 p hx u
  rw [hc, map_sum, sumIdentity_343 p hx]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [powIdentity_284 p hx, powEqMul_16 p hx, mulIdentity_687 p hx]
  rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | hpos
  · simp [h0]
  · rw [powEqZero_22 p hx (by omega), mul_zero, mul_zero]

private theorem powEqZero_20 (hx : CoeffSubfieldCondition k x) (u : F) {i : ℕ} (hi : i < p - 1) :
    subLtOut p x (u ^ i * derivationRatFunc k x u) = 0 := by
  have hNeInProof : ((i + 1 : ℕ) : F) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff F p]
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) (by omega)
  have key : ((i + 1 : ℕ) : F) * (u ^ i * derivationRatFunc k x u) = derivationRatFunc k x (u ^ (i + 1)) := by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel]
  have := congrArg (subLtOut p x) key
  rw [mulIdentity_687 p hx, valueEqZero_432 p hx] at this
  exact (mul_eq_zero.mp this).resolve_left hNeInProof

variable (k) in
private def subLt_2 (x f : F) : F := subLtOut p x (f ^ (p - 1) * derivationRatFunc k x f)

private theorem mulEqAdd_53 (hx : CoeffSubfieldCondition k x) (f g : F) :
    subLt_2 k p x (f * g) = f * subLt_2 k p x g + g * subLt_2 k p x f := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 :=
    ⟨p - 1, (Nat.sub_add_cancel (Fact.out : p.Prime).pos).symm⟩
  have e : (f * g) ^ (p - 1) * derivationRatFunc k x (f * g) =
      f ^ p * (g ^ (p - 1) * derivationRatFunc k x g) + g ^ p * (f ^ (p - 1) * derivationRatFunc k x f) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hq, Nat.add_sub_cancel]
    ring
  simp only [subLt_2]
  rw [e, addIdentity_131 p hx, powEqMul_16 p hx, powEqMul_16 p hx]

private theorem addIdentity_583 (hx : CoeffSubfieldCondition k x) (u : F) :
    subLt_2 k p x (1 + u) = subLt_2 k p x u := by
  simp only [subLt_2]
  rw [map_add, Derivation.map_one_eq_zero, zero_add, add_comm, add_pow, Finset.sum_mul,
    sumIdentity_343 p hx, Finset.sum_eq_single (p - 1)]
  · simp
  · intro b hb hNeInProof
    have hb' : b < p - 1 := by
      rw [Finset.mem_range] at hb
      omega
    have e : u ^ b * 1 ^ (p - 1 - b) * ((p - 1).choose b : F) * derivationRatFunc k x u =
        ((p - 1).choose b : F) * (u ^ b * derivationRatFunc k x u) := by ring
    rw [e, mulIdentity_687 p hx, powEqZero_20 p hx u hb', mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h

private theorem addIdentity_485 (hx : CoeffSubfieldCondition k x) (f g : F) :
    subLt_2 k p x (f + g) = subLt_2 k p x f + subLt_2 k p x g := by
  by_cases hf : f = 0
  · subst hf
    simp [subLt_2, valueEqZero_575 p hx]
  · have e : f + g = f * (1 + g / f) := by field_simp
    have e2 : g = f * (g / f) := by field_simp
    rw [e, mulEqAdd_53 p hx, addIdentity_583            p hx]
    conv_rhs => rw [e2, mulEqAdd_53 p hx]
    ring

private def derivationInProof_55 (hx : CoeffSubfieldCondition k x) : Derivation k F F :=
  Derivation.mk'
    { toFun := subLt_2 k p x
      map_add' := addIdentity_485 p hx
      map_smul' := fun c f => by
        simp only [RingHom.id_apply, Algebra.smul_def]
        rw [mulEqAdd_53 p hx]
        simp [subLt_2, Derivation.map_algebraMap, valueEqZero_575 p hx] }
    fun f g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
      exact mulEqAdd_53 p hx f g

private theorem powIdentity_312 (hx : CoeffSubfieldCondition k x) (t : F) :
    subLtOut p x (t ^ (p - 1) * derivationRatFunc k x t) = derivationRatFunc k x t := by
  have h := congrArg (fun d : Derivation k F F => d t)
    (dIdentity hx (derivationInProof_55 p hx))
  have h1 : derivationInProof_55 p hx x = 1 := by
    change subLtOut p x (x ^ (p - 1) * derivationRatFunc k x x) = 1
    rw [oneIdentity_3 hx, mul_one, powEqOne_5 p hx]
  simp only [h1, one_smul] at h
  exact h

theorem mulIdentity_165 {t : F} (hx : CoeffSubfieldCondition k x) (ht : CoeffSubfieldCondition k t) (h : F) :
    subLtOut p x (h * derivationRatFunc k x t) = subLtOut p t h * derivationRatFunc k x t := by
  obtain ⟨c, hc, -⟩ := sumIdentity_45 p ht h
  rw [subLtIdentity p ht c hc, hc, Finset.sum_mul, sumIdentity_343 p hx,
    Finset.sum_eq_single ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩]
  · rw [mul_assoc, powEqMul_16 p hx, powIdentity_312 p hx]
  · intro i _ hi
    have hi' : (i : ℕ) < p - 1 := by
      have h1 := i.2
      have h2 : (i : ℕ) ≠ p - 1 := fun e => hi (Fin.ext e)
      omega
    rw [mul_assoc, powEqMul_16 p hx, powEqZero_20 p hx t hi', mul_zero]
  · simp

theorem iffSubLtOut (hx : CoeffSubfieldCondition k x) (h : F) :
    subLtOut p x h = 0 ↔ ∃ u : F, h = derivationRatFunc k x u := by
  refine ⟨fun h0 => ?_, fun ⟨u, hu⟩ => hu ▸ valueEqZero_432 p hx u⟩
  have hlt : p - 1 < p := Nat.sub_lt (Fact.out : p.Prime).pos one_pos
  obtain ⟨c, hc, -⟩ := sumIdentity_45 p hx h
  have hc0 : c ⟨p - 1, hlt⟩ = 0 := by rw [← subLtIdentity p hx c hc]; exact h0
  refine ⟨∑ i : Fin p, (c i * (((i : ℕ) + 1 : ℕ) : F)⁻¹) ^ p * x ^ ((i : ℕ) + 1), ?_⟩
  rw [hc, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [powIdentity_284 p hx, Nat.add_sub_cancel, mul_pow, inv_pow, powEqN_2 p]
  by_cases hi : (i : ℕ) = p - 1
  · have : i = ⟨p - 1, hlt⟩ := Fin.ext hi
    rw [this, hc0]
    simp [(Fact.out : p.Prime).ne_zero]
  · have hNeInProof : (((i : ℕ) + 1 : ℕ) : F) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff F p]
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by have := i.2; omega)
    field_simp

end FunctionFieldDifferentials
