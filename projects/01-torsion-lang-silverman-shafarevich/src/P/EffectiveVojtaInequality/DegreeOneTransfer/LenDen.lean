import P.NumberFieldAbc.DenominatorBounds.EffectiveFormExplicitInequalities
import P.EffectiveVojtaInequality.DegreeOneCharPStep.WittVector5
import P.EffectiveVojtaInequality.DegreeOneCharPStep.MulLeAdd
import P.EffectiveVojtaInequality.DegreeOneCharPStep.PMemSubmoduleDep
import P.EffectiveVojtaInequality.DegreeOneCharPStep.Bottom

noncomputable section
namespace Arithmetic.FixedDegree
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.V Arithmetic.WittVectorMethod.RationalPointInProof
open Arithmetic.V.DegreeOneTransfer (specialize XIdentityGetCondition LeadInlCarrier InrInlCarrier)
open Arithmetic.V.EffectiveForm (Bounded)
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)
open Fintype (card)
open Arithmetic.AllDegreesForm

namespace TaylorExpansionEffectiveForm

variable {p : ℕ} [Fact p.Prime] {K S η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
  {n : ℕ}

private theorem mulLeAdd_11 (hL : UniformlyEncardCondition.PrimeCharPCondition_2) (x : η → WittVector p S) (a b : ℝ) :
    UniformlyEncardCondition.submoduleInProof_17 p K n x a * UniformlyEncardCondition.submoduleInProof_17 p K n x b ≤ UniformlyEncardCondition.submoduleInProof_17 p K n x (a + b) :=
  Submodule.mul_le.2 fun _ hy _ hz => (hL p K n η S x).2.2.1 a b _ _ hy hz

private theorem mLeMul (hL : UniformlyEncardCondition.PrimeCharPCondition_2) (x : η → WittVector p S) (M : Submodule K S) {a : ℝ}
    (ha : 0 ≤ a) : M ≤ M * UniformlyEncardCondition.submoduleInProof_17 p K n x a := fun m hm => by
  simpa using Submodule.mul_mem_mul hm ((hL p K n η S x).1 ha (hL p K n η S x).2.1)

omit [CharP K p] in
private theorem submoduleMapMonoLe_2 {κ : Type} (r : κ → WittVector p S) {k k' : ℕ} (h : k ≤ k') :
    submoduleInProof_57 p K n k r ≤ submoduleInProof_57 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ fun _ hQ =>
    depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans (by exact_mod_cast h))

private theorem powBoundInProof_516 {g k : ℕ} (hk : k ≤ g) :
    (g + 2) ^ 8 * k + (g + 2) ^ 8 * k + (g + 2) ^ 12 ≤ (g + 2) ^ 20 := by
  have h1 : (g + 2) ^ 8 * k ≤ (g + 2) ^ 12 :=
    calc (g + 2) ^ 8 * k ≤ (g + 2) ^ 8 * (g + 2) := Nat.mul_le_mul_left _ (by omega)
      _ = (g + 2) ^ 9 := (pow_succ _ _).symm
      _ ≤ (g + 2) ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : 3 * (g + 2) ^ 12 ≤ (g + 2) ^ 20 :=
    calc 3 * (g + 2) ^ 12 ≤ (g + 2) ^ 8 * (g + 2) ^ 12 :=
          Nat.mul_le_mul_right _
            (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ g + 2) 8))
      _ = (g + 2) ^ 20 := by rw [← pow_add]
  linarith

end TaylorExpansionEffectiveForm

open TaylorExpansionEffectiveForm in
theorem lenDen : TaylorExpansionEffectiveForm := by
  intro hL relativeFormAvoidsCenters γ ι ζ φ μ κ _ _ _ _ _ _ 𝒜 n k len g evalEqZero_3 den cof num ρ' hn hP hg hsize hb hLamBound_4 p _
    c' c hc hchain τ s s' hτ k' hk' S _ _ x E hE hnum 𝒪 𝓡
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (PrimeFieldClosure p) S).injective p
  obtain ⟨t, wittVector_116, u, hX, hWittVectorGt, hu, ht, hCof, hus, hDs, hSStrictBound, -, hSubfieldMembership⟩ :=
    wittVector_59 hL 𝒜 n k g den cof num hn hP hg hsize hb p c' c hc S (x ∘ .inl) E hE
  obtain ⟨𝒞, h0, hstepImpl, hlast⟩ := hchain S t wittVector_116 hWittVectorGt
  let y : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) → WittVector p S :=
    fun o => o.elim E (x ∘ .inl)
  let cS : γ → WittVector p S := fun a => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c a)
  let J := UniformlyEncardCondition.submoduleInProof_17 p (PrimeFieldClosure p) n y
  let subfieldElim_3 := UniformlyEncardCondition.submoduleInProof_17 p (PrimeFieldClosure p) n (fun o : Option ι => o.elim wittVector_116 t) k
  let subfieldDerivation := submoduleInProof_57 p (PrimeFieldClosure p) n k fun i => derivationInProof_2 cS t (𝒜.ρ i)
  obtain ⟨hmono, -, -, -, -, -, -, hsub⟩ := hL p (PrimeFieldClosure p) n _ S y
  have hKLeG : k ≤ g := by omega
  have hKBound_7 : (g + 2) ^ 20 ≤ k' := hk'
  have hsum := powBoundInProof_516 hKLeG
  have hA : (g + 2) ^ 8 * k + (g + 2) ^ 8 * k ≤ k' :=
    (Nat.le_add_right _ _).trans (hsum.trans hKBound_7)
  have hLeAddRightIdentity : g ≤ k' := (Nat.le_add_right g 2).trans ((Nat.le_self_pow (by norm_num) _).trans hKBound_7)
  have hO : subfieldElim_3 ≤ J (((g + 2) ^ 8 * k : ℕ) : ℝ) := by
    have := hsub (Option ι) (fun o => o.elim wittVector_116 t) ((g + 2) ^ 8) k fun o => by
      cases o; exacts [hCof, ht _]
    simpa using this
  have hρ : ∀ i, derivationInProof_2 cS t (𝒜.ρ i) = mvPolynomialWittVector p (PrimeFieldClosure p) (x ∘ .inl) (specialize c' (ρ' i)) * u := by
    intro i
    rw [DegreeOneTransfer.DenCofCondition.derivationIdentity_4, hLamBound_4 (WittVector p S)
      (fun a => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c' a)) (x ∘ .inl) cS t
      (fun a => by rw [hc a, map_mul]) hX i]
    linear_combination (-derivationInProof_2 cS t (𝒜.ρ i)) * hu
  have hR : subfieldDerivation ≤ 𝓡 * J (((g + 2) ^ 8 * k : ℕ) : ℝ) :=
    (congrArg (fun r => submoduleInProof_57 p (PrimeFieldClosure p) n k r) (funext hρ)).le.trans
      ((mulLeAdd_10 hL _ _ u hus k).trans (mul_le_mul' (submoduleMapMonoLe_2 _ (hKLeG.trans hLeAddRightIdentity)) le_rfl))
  have hc0 : (0 : ℝ) ≤ (((g + 2) ^ 8 * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have key : ∀ C : Submodule (PrimeFieldClosure p) S, (C ⊔ subfieldDerivation) * subfieldElim_3 ≤
      (C ⊔ 𝓡) * J ((((g + 2) ^ 8 * k : ℕ) : ℝ) + (((g + 2) ^ 8 * k : ℕ) : ℝ)) := fun C =>
    calc (C ⊔ subfieldDerivation) * subfieldElim_3
        ≤ (C ⊔ 𝓡) * J (((g + 2) ^ 8 * k : ℕ) : ℝ) * J (((g + 2) ^ 8 * k : ℕ) : ℝ) :=
          mul_le_mul' (sup_le ((mLeMul hL _ C hc0).trans (mul_le_mul' le_sup_left le_rfl))
            (hR.trans (mul_le_mul' le_sup_right le_rfl))) hO
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul' le_rfl (mulLeAdd_11 hL _ _ _)
  have hprev : ∀ C : Submodule (PrimeFieldClosure p) S,
      (C ⊔ subfieldDerivation) * subfieldElim_3 * J (((g + 2) ^ 12 : ℕ) : ℝ) ≤ (C ⊔ 𝓡) * 𝒪 := by
    intro C
    refine (mul_le_mul' (key C) le_rfl).trans ?_
    rw [mul_assoc]
    refine mul_le_mul' le_rfl ((mulLeAdd_11 hL _ _ _).trans (hmono ?_))
    exact_mod_cast hsum.trans hKBound_7
  refine ⟨𝒞, h0, fun a ha => ⟨(hstepImpl a ha).1.trans (hO.trans (hmono ?_)), fun q hq => ?_⟩, ?_⟩
  · exact_mod_cast (Nat.le_add_right _ _).trans hA
  · obtain ⟨P, R, hPMemSubmoduleDep, coneInProof_46, aevalCoeff_5, hqPImpl, hPR⟩ := pMemSubmoduleDep_4 relativeFormAvoidsCenters 𝒜 n k g den cof num hn hP hg
      hb p c' c hc τ s s' hτ k' hKBound_7 S x E hE hnum t wittVector_116 hX hWittVectorGt hDs hSubfieldMembership (evalEqZero_3 a) q
      ((𝒞 a ⊔ subfieldDerivation) * subfieldElim_3) fun f => (hstepImpl a ha).2 f hq
    exact ⟨P, R, hPMemSubmoduleDep, coneInProof_46, aevalCoeff_5, sup_le_sup_left (hprev _) _ hqPImpl, hprev _ hPR⟩
  · refine ((key _).trans (mul_le_mul' le_rfl (hmono ?_))) hlast
    exact_mod_cast hA

end Arithmetic.FixedDegree
