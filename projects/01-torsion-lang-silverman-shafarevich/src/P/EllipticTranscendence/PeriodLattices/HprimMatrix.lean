import Mathlib
import P.EllipticTranscendence.PeriodLattices.LogCondition
import P.EllipticTranscendence.PeriodLattices.ArithmeticAbelianHeights

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.G

namespace EntryEmptyValTheory

theorem valueNeZero_434 (L : PeriodPair) (β : ℂ) (g : Matrix (Fin 2) (Fin 2) ℤ) (hdetImpl : 0 < g.det)
    (h1 : β * L.ω₁ = (g 0 0 : ℂ) * L.ω₁ + (g 0 1 : ℂ) * L.ω₂)
    (h2 : β * L.ω₂ = (g 1 0 : ℂ) * L.ω₁ + (g 1 1 : ℂ) * L.ω₂) : β ≠ 0 := by
  intro hb
  subst hb
  have e1 := LinearIndependent.pair_iff.mp L.indep (g 0 0 : ℝ) (g 0 1 : ℝ)
    (by simp only [Complex.real_smul, Complex.ofReal_intCast]; linear_combination -h1)
  have e2 := LinearIndependent.pair_iff.mp L.indep (g 1 0 : ℝ) (g 1 1 : ℝ)
    (by simp only [Complex.real_smul, Complex.ofReal_intCast]; linear_combination -h2)
  have a : g 0 0 = 0 := by exact_mod_cast e1.1
  have b : g 0 1 = 0 := by exact_mod_cast e1.2
  have c : g 1 0 = 0 := by exact_mod_cast e2.1
  have d : g 1 1 = 0 := by exact_mod_cast e2.2
  rw [Matrix.det_fin_two, a, b, c, d] at hdetImpl
  simp at hdetImpl

end EntryEmptyValTheory

theorem hprimMatrix : JInvariantUnlikelyIntersections.G.MaxSynthPendingDepthMemZmultiplesTheory.PeriodPairMatrixCondition_2 := by
  intro L β g hprim hdetImpl h1 h2
  have hb := EntryEmptyValTheory.valueNeZero_434 L β g hdetImpl h1 h2
  obtain ⟨γ, γ', hg⟩ := JInvariantUnlikelyIntersections.J.detIdentityNPos g hprim hdetImpl
  have hγ := γ.2
  have hγ' := γ'.2
  rw [Matrix.det_fin_two] at hγ hγ'
  have entry : ∀ i j, g i j = ((γ' : Matrix (Fin 2) (Fin 2) ℤ) * JInvariantUnlikelyIntersections.J.ringHomEqSupport g.det *
      (γ : Matrix (Fin 2) (Fin 2) ℤ)) i j := fun i j => by rw [← hg]
  have hEntryIdentity := entry 0 0
  have mulVecMulVecMulVecSmulMem := entry 0 1
  have hGBound := entry 1 0
  have mulVecMulVecMulVecSmulMem_2 := entry 1 1
  simp only [JInvariantUnlikelyIntersections.J.ringHomEqSupport, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at hEntryIdentity mulVecMulVecMulVecSmulMem hGBound mulVecMulVecMulVecSmulMem_2
  set p := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0
  set q := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1
  set r := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0
  set s := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1
  set p' := (γ' : Matrix (Fin 2) (Fin 2) ℤ) 0 0
  set q' := (γ' : Matrix (Fin 2) (Fin 2) ℤ) 0 1
  set r' := (γ' : Matrix (Fin 2) (Fin 2) ℤ) 1 0
  set s' := (γ' : Matrix (Fin 2) (Fin 2) ℤ) 1 1
  have E1Impl : -r' * g 0 0 + p' * g 1 0 = r := by
    rw [hEntryIdentity, hGBound]; linear_combination r * hγ'
  have E2 : -r' * g 0 1 + p' * g 1 1 = s := by
    rw [mulVecMulVecMulVecSmulMem, mulVecMulVecMulVecSmulMem_2]; linear_combination s * hγ'
  have hAddIdentity_315 : (-(r' : ℂ)) * (g 0 0 : ℂ) + (p' : ℂ) * (g 1 0 : ℂ) = (r : ℂ) := by exact_mod_cast E1Impl
  have hAddIdentity_336 : (-(r' : ℂ)) * (g 0 1 : ℂ) + (p' : ℂ) * (g 1 1 : ℂ) = (s : ℂ) := by exact_mod_cast E2
  have naturalInProof_45 : (p : ℂ) * s - q * r = 1 := by exact_mod_cast hγ
  have hLatticeEqBy_2 : ∀ y ∈ L.lattice, β * y ∈ L.lattice := by
    intro y hy
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hy
    refine PeriodPair.mem_lattice.mpr ⟨m * g 0 0 + n * g 1 0, m * g 0 1 + n * g 1 1, ?_⟩
    push_cast
    linear_combination (-(m : ℂ)) * h1 - (n : ℂ) * h2
  refine ⟨((p : ℂ) * L.ω₁ + (q : ℂ) * L.ω₂) / β, fun z => ⟨fun hz => ?_, fun ⟨k, hk⟩ => ?_⟩⟩
  · obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hz
    refine ⟨a * s - b * r, PeriodPair.mem_lattice.mpr ⟨(b * p - a * q) * (-r'), (b * p - a * q) * p', ?_⟩⟩
    apply mul_left_cancel₀ hb
    have hw : β * (((p : ℂ) * L.ω₁ + (q : ℂ) * L.ω₂) / β) = (p : ℂ) * L.ω₁ + (q : ℂ) * L.ω₂ := by
      field_simp
    rw [mul_sub, mul_left_comm, hw]
    push_cast
    linear_combination hab + ((a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂) * naturalInProof_45
      - ((b : ℂ) * p - (a : ℂ) * q) * (r' : ℂ) * h1 + ((b : ℂ) * p - (a : ℂ) * q) * (p' : ℂ) * h2
      + ((b : ℂ) * p - (a : ℂ) * q) * L.ω₁ * hAddIdentity_315 + ((b : ℂ) * p - (a : ℂ) * q) * L.ω₂ * hAddIdentity_336
  · have hm := hLatticeEqBy_2 _ hk
    have hw : β * (((p : ℂ) * L.ω₁ + (q : ℂ) * L.ω₂) / β) = (p : ℂ) * L.ω₁ + (q : ℂ) * L.ω₂ := by
      field_simp
    have complexInProof_8 : β * ((k : ℂ) * (((p : ℂ) * L.ω₁ + (q : ℂ) * L.ω₂) / β)) ∈ L.lattice := by
      rw [mul_left_comm, hw]
      exact PeriodPair.mem_lattice.mpr ⟨k * p, k * q, by push_cast; ring⟩
    have := add_mem hm complexInProof_8
    rwa [← mul_add, sub_add_cancel] at this

end JInvariantUnlikelyIntersections.G
