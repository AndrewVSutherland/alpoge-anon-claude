import P.FixedDegreeWittMethod.CharacteristicPElimination.AlgebIdentityHQ
import P.FixedDegreeWittMethod.CharacteristicPElimination.PowZeroPowOne
import P.FixedDegreeWittMethod.CharacteristicPElimination.EvalEqZero

noncomputable section
namespace Arithmetic.FixedDegree
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

private theorem denInlGt_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β S : Type}
    [CommRing S] [Algebra K S] (hn : 0 < n) (den : MvPolynomial α (WittVector p K))
    (x : Pt p (α ⊕ β) S) :
    ev K (fun _ : α ⊕ β => n) x (aevalIdentityInl p K n (β := β) den) =
      (mvPolynomialWittVector p K (x ∘ Sum.inl) den).coeff 0 ^ p ^ (n - 1) := by
  simp only [aevalIdentityInl, map_pow]
  congr 1
  have key : ∀ W : WittVector p (MatrixCoeffCarrier K n (α ⊕ β)), ev K (fun _ : α ⊕ β => n) x (W.coeff 0) =
      WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom W) :=
    fun W => by simp [WittVector.map_coeff]
  rw [key]
  change WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom
      (eval₂ (WittVector.map (algebraMap K (MatrixCoeffCarrier K n (α ⊕ β)))) (fun a => aevalIdentity p _ K (Sum.inl a))
        den)) =
    WittVector.constantCoeff (eval₂ (WittVector.map (algebraMap K S)) (x ∘ Sum.inl) den)
  rw [eval₂_comp_left, eval₂_comp_left, eval₂_comp_left]
  congr 1
  · ext w
    simp [WittVector.map_coeff]
  · funext a
    simp only [ev, AlgHom.toRingHom_eq_coe, aevalIdentity, Function.comp_apply,
      WittVector.constantCoeff_apply, WittVector.map_coeff, WittVector.coeff_mk, hn, ↓reduceDIte,
      RingHom.coe_coe]
    exact aeval_X _ _

theorem specIdentityLen : RelativeFormEffectiveFormCondition := by
  intro hGGIndepHspanHsize monotoneWittVector specIdentity N n k H len t c hn hc k' hk' p _ α β κ _ _ _ den num ρ u τ γ hden
    hnum hρ hτ hkill_4 x hx hkill
  by_cases h0 : aevalIdentityInl p (PrimeFieldClosure p) n (β := β) den = 0
  · have h := congrArg (ev (PrimeFieldClosure p) (fun _ : α ⊕ β => n) fun l => x (.inl l)) h0
    rw [denInlGt_2 hn, map_zero] at h
    have hw : mvPolynomialWittVector p (PrimeFieldClosure p) ((fun l => x (.inl l)) ∘ Sum.inl) den =
        eval (fun l => x (.inl (.inl l))) den := by
      simp only [mvPolynomialWittVector, coe_eval₂Hom, eval]
      congr 1
    rw [hw] at h
    exact pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) |>.mp h
  obtain ⟨T, hpullImpl, honeImpl, hdegImpl, hvan⟩ :=
    (hGGIndepHspanHsize p (PrimeFieldClosure p) n).1 α β den num N 1 hn one_pos hden hnum h0
  let D : RelativeFormEffectiveFormCondition.DataImpl p α β κ :=
    { n := n, N := N, k := k, H := H, len := len, t := t, c := c, k' := k', den := den,
      num := num, ρ := ρ, u := u, τ := τ, γ := γ, nStrictBound := hn, rangeIdentity_9 := hc, hPowBound_30 := hk',
      hDenLeN := hden, num_le := hnum, hTotalDegreeLeN := hρ, hValueNonneg_11 := hτ, hSubfieldNeZero := h0, T := T,
      topLeMapMatrix := hpullImpl, T_one := by rw [honeImpl, mul_one],
      natDegreeLeAdd := fun ω t₀ δ A ht₀ hω hA => by simpa only [mul_one] using hdegImpl ω t₀ δ A ht₀ hω hA,
      submoduleDepSubfield := fun b A hb hA hV => by simpa [maximalIdealIdentity, submoduleInProof_15] using hvan b A hb hA hV,
      primeCharP_2 := (hGGIndepHspanHsize p (PrimeFieldClosure p) n).2.2.2.1, monotoneWittVector := monotoneWittVector, specIdentity := specIdentity }
  obtain ⟨𝒞, h𝒞⟩ := D.existsSubmoduleSubfield hkill_4
  have lenInProof_12 : ∀ a ≤ D.len, D.ContainsSpecialLinearNumberField 𝒞 a := by
    intro a
    induction a with
    | zero => exact fun _ => D.powZeroPowOne 𝒞 h𝒞
    | succ a ih => exact fun ha => D.algebIdentityHQ 𝒞 h𝒞 ha (ih (Nat.le_of_succ_le ha))
  exact D.evalEqZero_46 𝒞 h𝒞 (lenInProof_12 _ le_rfl) x hx hkill

end Arithmetic.FixedDegree
