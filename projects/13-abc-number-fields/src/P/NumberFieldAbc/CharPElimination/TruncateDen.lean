import P.NumberFieldAbc.DenominatorBounds.EffectiveFormExplicitInequalities
import P.NumberFieldAbc.CharPElimination.AlgebIdentityHQ
import P.NumberFieldAbc.CharPElimination.PowZeroPowOne
import P.NumberFieldAbc.CharPElimination.EvalEqZero
import P.NumberFieldAbc.CharPElimination.WittVector
import P.NumberFieldAbc.CharPElimination.Coeff
import P.NumberFieldAbc.CharPElimination.PMemSubmoduleDep

noncomputable section
namespace Arithmetic.FixedDegree
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof

namespace RelativeFormEffectiveFormCondition_2

variable {p : ℕ} {K : Type} [Field K]

theorem aevalIdentity_11 [Fact p.Prime] {ι S S' : Type} [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S'] (dep : ι → ℕ) (f : S →ₐ[K] S') (z : Pt p ι S) (Q : idealMvPowerSeries K dep) :
    ev K dep (Pt.map f.toRingHom z) Q = f (ev K dep z Q) := by
  unfold ev
  rw [← AlgHom.comp_apply, comp_aeval]
  simp [Pt.map, WittVector.map_coeff]

theorem evalIdentity_5 {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z z' : Pt p ι S)
    (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) :
    ev K (fun _ : ι => n) z = ev K (fun _ : ι => n) z' := by
  unfold ev
  congr 1
  funext v
  exact h _ _ v.2

theorem wittVectorIdentity_87 [Fact p.Prime] {α S : Type} [CommRing S] [Algebra K S] (n : ℕ)
    (z z' : Pt p α S) (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (z' l))
    (P : MvPolynomial α (WittVector p K)) :
    WittVector.truncate n (mvPolynomialWittVector p K z P) = WittVector.truncate n (mvPolynomialWittVector p K z' P) := by
  unfold mvPolynomialWittVector
  rw [← RingHom.comp_apply, comp_eval₂Hom, ← RingHom.comp_apply, comp_eval₂Hom]
  congr 2
  funext l
  exact h l

theorem wittVectorEqSubfield [Fact p.Prime] {α S S' : Type} [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S']
    (f : S →ₐ[K] S') (z : Pt p α S) (P : MvPolynomial α (WittVector p K)) :
    WittVector.map f.toRingHom (mvPolynomialWittVector p K z P) = mvPolynomialWittVector p K (Pt.map f.toRingHom z) P := by
  unfold mvPolynomialWittVector
  rw [← RingHom.comp_apply, comp_eval₂Hom]
  have hf : (WittVector.map (p := p) f.toRingHom).comp (WittVector.map (algebraMap K S)) =
      WittVector.map (algebraMap K S') :=
    RingHom.ext fun w => WittVector.ext fun j => by simp [WittVector.map_coeff]
  rw [hf]
  rfl

theorem depEqCoeff {ι S : Type} [CommRing S] [Algebra K S] (dep : ι → ℕ) (z : Pt p ι S) (v : elimInr dep) :
    ev K dep z (X v) = (z v.1.1).coeff v.1.2 :=
  aeval_X _ _

theorem wittVectorIdentity_2 [Fact p.Prime] {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ)
    (z : Pt p ι S) (l : ι) :
    WittVector.truncate n
        (Pt.map (ev K (fun _ : ι => n) z).toRingHom (aevalIdentity p (fun _ : ι => n) K) l) =
      WittVector.truncate n (z l) := by
  ext j
  simp only [WittVector.coeff_truncate, Pt.map, WittVector.map_coeff, aevalIdentity, WittVector.coeff_mk, j.2,
    dite_true]
  exact depEqCoeff _ z _

section Universal
variable (p K) [Fact p.Prime] (n : ℕ) {α β : Type}
  (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K))

def aevalIdentityDen : MatrixCoeffCarrier K n α := (mvPolynomialWittVector p K (aevalIdentity p (fun _ : α => n) K) den).coeff 0

abbrev LocalizationAwayCarrier_4 : Type := Localization.Away (aevalIdentityDen p K n den)

def denInProof_2 : Pt p α (LocalizationAwayCarrier_4 p K n den) :=
  Pt.map (IsScalarTower.toAlgHom K (MatrixCoeffCarrier K n α) (LocalizationAwayCarrier_4 p K n den)).toRingHom
    (aevalIdentity p (fun _ : α => n) K)

theorem denEqAlgebraMap :
    (mvPolynomialWittVector p K (denInProof_2 p K n den) den).coeff 0 =
      algebraMap _ (LocalizationAwayCarrier_4 p K n den) (aevalIdentityDen p K n den) := by
  rw [denInProof_2, ← wittVectorEqSubfield, WittVector.map_coeff]
  rfl

def wittVectorDen [CharP (LocalizationAwayCarrier_4 p K n den) p] : (WittVector p (LocalizationAwayCarrier_4 p K n den))ˣ :=
  WittVector.mkUnit (a := (IsLocalization.Away.algebraMap_isUnit (aevalIdentityDen p K n den)).unit)
    (A := mvPolynomialWittVector p K (denInProof_2 p K n den) den) (by
      rw [denEqAlgebraMap, IsUnit.unit_spec])

def denInProof [CharP (LocalizationAwayCarrier_4 p K n den) p] : Pt p (α ⊕ β) (LocalizationAwayCarrier_4 p K n den) :=
  Sum.elim (denInProof_2 p K n den) fun l =>
    ↑(wittVectorDen p K n den)⁻¹ * mvPolynomialWittVector p K (denInProof_2 p K n den) (num l)

theorem denIdentity_12 (hn : 0 < n) {S : Type} [CommRing S] [Algebra K S] (x : Pt p α S) :
    ev K (fun _ : α => n) x (aevalIdentityDen p K n den) = (mvPolynomialWittVector p K x den).coeff 0 := by
  have h := congrArg (fun w => TruncatedWittVector.coeff ⟨0, hn⟩ w)
    (wittVectorIdentity_87 n _ x (wittVectorIdentity_2 (K := K) n x) den)
  simp only [WittVector.coeff_truncate] at h
  rw [← h, ← wittVectorEqSubfield, WittVector.map_coeff]
  rfl

def denInProof_6 (hn : 0 < n) {S : Type} [CommRing S] [Algebra K S] (x : Pt p α S)
    (h : IsUnit ((mvPolynomialWittVector p K x den).coeff 0)) : LocalizationAwayCarrier_4 p K n den →ₐ[K] S :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (aevalIdentityDen p K n den))
    (f := ev K (fun _ : α => n) x) (by
    rintro ⟨_, k, rfl⟩
    rw [map_pow, denIdentity_12 p K n den hn]
    exact h.pow k)

theorem denIdentity_10 (hn : 0 < n) {S : Type} [CommRing S] [Algebra K S] (x : Pt p α S)
    (h : IsUnit ((mvPolynomialWittVector p K x den).coeff 0)) (r : MatrixCoeffCarrier K n α) :
    denInProof_6 p K n den hn x h (algebraMap _ _ r) = ev K (fun _ : α => n) x r := by
  rw [denInProof_6, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  rfl

theorem denIdentity_7 [CharP (LocalizationAwayCarrier_4 p K n den) p] (hn : 0 < n) {S : Type} [CommRing S]
    [Algebra K S]
    (x : Pt p (α ⊕ β) S) (h : IsUnit ((mvPolynomialWittVector p K (x ∘ .inl) den).coeff 0))
    (hAevalIdentity_6 : ∀ l, mvPolynomialWittVector p K (x ∘ .inl) den * x (.inr l) = mvPolynomialWittVector p K (x ∘ .inl) (num l))
    (A : MatrixCoeffCarrier K n (α ⊕ β)) :
    ev K _ x A = denInProof_6 p K n den hn (x ∘ .inl) h (ev K _ (denInProof p K n den num) A) := by
  set ψ := denInProof_6 p K n den hn (x ∘ .inl) h
  have transcendentalAlgebraMap_9 : ∀ a, WittVector.truncate n (Pt.map ψ.toRingHom (denInProof_2 p K n den) a) =
      WittVector.truncate n (x (.inl a)) := by
    intro a
    have e : Pt.map ψ.toRingHom (denInProof_2 p K n den) a =
        Pt.map (ev K (fun _ : α => n) (x ∘ .inl)).toRingHom (aevalIdentity p (fun _ : α => n) K) a := by
      refine WittVector.ext fun j => ?_
      simp only [Pt.map, denInProof_2, WittVector.map_coeff]
      exact denIdentity_10 p K n den hn _ h _
    rw [e, wittVectorIdentity_2]
    rfl
  have hP : ∀ P, WittVector.truncate n
      (WittVector.map ψ.toRingHom (mvPolynomialWittVector p K (denInProof_2 p K n den) P)) =
      WittVector.truncate n (mvPolynomialWittVector p K (x ∘ .inl) P) := fun P => by
    rw [wittVectorEqSubfield]
    exact wittVectorIdentity_87 n _ _ transcendentalAlgebraMap_9 P
  have key : ∀ l, WittVector.truncate n (Pt.map ψ.toRingHom (denInProof p K n den num) l) =
      WittVector.truncate n (x l) := by
    rintro (a | l)
    · exact transcendentalAlgebraMap_9 a
    · have hinv : WittVector.truncate n (WittVector.map ψ.toRingHom ↑(wittVectorDen p K n den)⁻¹) *
          WittVector.truncate n (mvPolynomialWittVector p K (x ∘ .inl) den) = 1 := by
        have hu1 : (↑(wittVectorDen p K n den) : WittVector p (LocalizationAwayCarrier_4 p K n den)) =
            mvPolynomialWittVector p K (denInProof_2 p K n den) den := WittVector.coe_mkUnit _
        rw [← hP, ← hu1, ← map_mul, ← map_mul, Units.inv_mul, map_one, map_one]
      have e : Pt.map ψ.toRingHom (denInProof p K n den num) (.inr l) =
          WittVector.map ψ.toRingHom ↑(wittVectorDen p K n den)⁻¹ *
            WittVector.map ψ.toRingHom (mvPolynomialWittVector p K (denInProof_2 p K n den) (num l)) := map_mul _ _ _
      rw [e, map_mul, hP, ← hAevalIdentity_6 l, map_mul, ← mul_assoc, hinv, one_mul]
  rw [← aevalIdentity_11, evalIdentity_5 n x (Pt.map ψ.toRingHom (denInProof p K n den num))]
  intro l j hj
  have := congrArg (fun w => TruncatedWittVector.coeff ⟨j, hj⟩ w) (key l)
  simpa only [WittVector.coeff_truncate] using this.symm

end Universal

theorem polynomialDegreeModByMonicLt : PrimeCharPCondition_27 := by
  intro p _ K α β S _ _ _ _ n den num x A hn hinj h0 hAevalIdentity_6 hA
  have hu : IsUnit ((mvPolynomialWittVector p K (x ∘ .inl) den).coeff 0) := isUnit_iff_ne_zero.mpr h0
  have : Nontrivial (LocalizationAwayCarrier_4 p K n den) :=
    (denInProof_6 p K n den hn _ hu).toRingHom.domain_nontrivial
  have : CharP (LocalizationAwayCarrier_4 p K n den) p :=
    charP_of_injective_algebraMap (algebraMap K _).injective p
  have hzeroImpl : ev K _ (denInProof p K n den num) A = 0 := by
    obtain ⟨⟨r, m⟩, hrm⟩ := IsLocalization.surj (Submonoid.powers (aevalIdentityDen p K n den))
      (ev K _ (denInProof p K n den num) A)
    have h1 := congrArg (denInProof_6 p K n den hn _ hu) hrm
    rw [map_mul, ← denIdentity_7 p K n den num hn x hu hAevalIdentity_6 A, hA, zero_mul, denIdentity_10] at h1
    have hr : r = 0 := hinj (by rw [← h1, map_zero])
    rw [hr, map_zero] at hrm
    exact (IsLocalization.map_units _ m).mul_left_eq_zero.mp hrm
  intro S' _ _ x' h0Impl hSysIdentity
  rw [denIdentity_7 p K n den num hn x' (isUnit_iff_ne_zero.mpr h0Impl) hSysIdentity A, hzeroImpl, map_zero]

end RelativeFormEffectiveFormCondition_2

open RelativeFormEffectiveFormCondition_2 in
theorem truncateInProof_2 : RelativeFormEffectiveFormCondition_2 := fun _ => polynomialDegreeModByMonicLt

end Arithmetic.FixedDegree

end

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

end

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

private theorem mLeMul (hL : UniformlyEncardCondition.PrimeCharPCondition_2) (x : η → WittVector p S)
    (M : Submodule K S) {a : ℝ}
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

end
