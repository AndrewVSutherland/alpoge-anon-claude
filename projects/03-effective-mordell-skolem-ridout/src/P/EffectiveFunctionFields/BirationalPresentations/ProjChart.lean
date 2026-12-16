module
public import P.EffectiveFunctionFields.BirationalPresentations.BirationalData

public section

noncomputable section
namespace Arithmetic.CurveReduction.EffectiveFormImpl
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module Arithmetic.V.EffectiveForm
open Arithmetic.modularFormCard (varLocalHeight logDiscr)
open Fintype (card)

private theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded g P) : Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem boundedDegreeMvPolynomial_2 {σ : Type} (g : ℕ) : Bounded g (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simpa [support_one] using Nat.one_le_two_pow⟩

private theorem addBound_518 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b + b ≤ G b := by
  have h : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG.2 b]

private theorem logDiscrNonneg_2 (F : Type) [Field F] [NumberField F] : 0 ≤ logDiscr F := by
  have h : (1 : ℝ) ≤ |((discr F : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold logDiscr
  linarith

private theorem aevalIff_79 {F ι : Type} [Field F] [NumberField F] (x : ι → 𝓞 F)
    (q : MvPolynomial ι ℤ) : aeval (fun l ↦ (x l : F)) q = 0 ↔ aeval x q = 0 := by
  rw [show (fun l ↦ (x l : F)) = algebraMap (𝓞 F) F ∘ x from rfl, aeval_algebraMap_apply]
  exact map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)

private theorem arithmeticIdeal {ι R : Type} [CommRing R] {S : Set (MvPolynomial ι ℤ)} {x : ι → R}
    (h : AevalCondition_7 S x) : Arithmetic.CurveReduction.AevalCondition_11 (Ideal.span S) x := fun _ hq ↦
  RingHom.mem_ker.mp (Ideal.span_le.mpr (fun q hq ↦ RingHom.mem_ker.mpr (h q hq)) hq)

theorem projChart : LiftValuationConditionCondition_5 := by
  classical
  intro _ G G' hL proj chartImpl diag ι ι' _ _ S u g hcard hS F _ _ hF J γ x t τ hJImpl hzeroImpl hh hγ hM
  have hG := hL.1
  have hidImpl : id ≤ G := fun b ↦ (Nat.le_add_right b b).trans (addBound_518 hG b)
  have hle : ∀ n, g ≤ G^[n] g := fun n ↦ Function.id_le_iterate_of_id_le hidImpl n g
  have hg0 : 0 < g := (Fintype.card_pos_iff.mpr ⟨u⟩).trans_le (by omega)
  have hcardImpl : card ι + card (ι ⊕ ι') ≤ G g := by
    rw [Fintype.card_sum]; exact le_trans (by omega) (addBound_518 hG g)
  obtain ⟨S', D', hS', hD', hzero', hne', lift⟩ := proj ι (ι ⊕ ι') Sum.inl F (G g) S 1 _ hcardImpl
    (fun q hq ↦ boundedDegree (hle 1) (hS q hq)) (boundedDegreeMvPolynomial_2 _) hzeroImpl (by simp)
  obtain ⟨𝒟, hsize, hDerivInProof_12⟩ := chartImpl ι F (G (G g)) S' D' (fun l ↦ (x l : F))
    (le_trans (by omega) (hle 2)) hS' hD' hzero' hne'
  have hG' : (G (G (G (G g))) : ℝ) ≤ G' g := by
    exact_mod_cast (Function.monotone_iterate_of_id_le hidImpl (by norm_num : 4 ≤ 99) g).trans (hL.2 g)
  have hD0 := logDiscrNonneg_2 F
  have hJ0Impl : 0 ≤ J := (mul_nonneg (Nat.cast_nonneg _) hD0).trans hJImpl
  have hg3 : (g : ℝ) ≤ G (G (G g)) := by exact_mod_cast hle 3
  have hmult : PrimeSubfieldCondition_38 (Set.range 𝒟.rel) 𝒟.E u (G (G (G g))) τ γ := by
    have up : ∀ (p : ℕ) [Fact p.Prime] (y : Pt p ι (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)),
        AevalConditionAevalCondition (Set.range 𝒟.rel) 𝒟.E y → ∃ z : Pt p (ι ⊕ ι') (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p),
          Arithmetic.CurveReduction.AevalCondition_11 (Ideal.span S) z ∧ z ∘ Sum.inl = y := by
      intro p _ y hy
      have hE : aeval y 𝒟.E ≠ 0 := fun h ↦ hy.2 (by rw [h, WittVector.zero_coeff])
      have hDy : (aeval y D').coeff 0 ≠ 0 := by
        obtain ⟨c, hc⟩ := hDerivInProof_12.dvd
        intro h
        apply hy.2
        rw [hc, map_mul, WittVector.mul_coeff_zero, h, zero_mul]
      obtain ⟨z, hz, rfl⟩ := lift p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) y ⟨hDerivInProof_12.inside _ y hy.1 hE, hDy⟩
      exact ⟨z, arithmeticIdeal hz.1, rfl⟩
    intro p _ hp y hy
    obtain ⟨z, hz, rfl⟩ := up p y hy
    have hgp : g < p := (hle 3).trans_lt hp
    obtain ⟨P, R, hPMemSubmoduleDep, hP, hR, hP0, hPR⟩ := hM p hgp z hz
    have mono : ∀ Q, Q ∈ submoduleDep p (fun _ : ι ↦ 2) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) 1 g →
        Q ∈ submoduleDep p (fun _ : ι ↦ 2) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) 1 (G (G (G g))) :=
      fun _ hQ ↦ depIffSupport.2 fun a ha ↦ (depIffSupport.1 hQ a ha).trans hg3
    refine ⟨P, R, hPMemSubmoduleDep, mono P hP, mono R hR, hP0, fun y' hy' ↦ ?_⟩
    obtain ⟨z', hz', rfl⟩ := up p y' hy'
    exact hPR z' hz'
  have key := diag ι 𝒟 u _ hsize F (hF.trans (by exact_mod_cast hle 3)) J γ x τ
    ((mul_le_mul_of_nonneg_right hG' hD0).trans hJImpl)
    (fun q hq ↦ (aevalIff_79 x q).1 (hDerivInProof_12.zero q hq))
    (fun h ↦ hDerivInProof_12.ne_zero ((aevalIff_79 x _).2 h))
    (fun l ↦ ⟨(hh l).1, (hh l).2.trans hg3⟩) hγ hmult
  refine key.trans_le (mul_le_mul_of_nonneg_right ?_ hJ0Impl)
  gcongr

end Arithmetic.CurveReduction.EffectiveFormImpl
