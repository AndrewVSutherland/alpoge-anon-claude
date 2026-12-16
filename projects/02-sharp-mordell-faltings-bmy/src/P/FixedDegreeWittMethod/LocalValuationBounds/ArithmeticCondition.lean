module
public import P.FixedDegreeWittMethod.LocalValuationBounds.ArithmeticSubmoduleMatrixCondition

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.Loc
open Polynomial ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.WittVectorMethod.Core

theorem renameIdentity_13 {γ ι ι' S : Type} [CommRing S] (c : γ → ℤ) (x : ι' → S) (e : ι → ι') :
    (polynomialAlgebraicNumbers c x).comp (MvPolynomial.rename (R := ℤ) (Sum.map (id : γ → γ) e)).toRingHom = polynomialAlgebraicNumbers c (x ∘ e) := by
  refine RingHom.ext fun P => ?_
  show MvPolynomial.eval₂ _ _ (MvPolynomial.rename _ P) = MvPolynomial.eval₂ _ _ P
  rw [MvPolynomial.eval₂_rename, Sum.elim_comp_map]
  rfl

theorem coeffNeZero_2 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Nontrivial S]
    {w : WittVector p S} (hw : IsUnit w) : w.coeff 0 ≠ 0 :=
  (hw.map (WittVector.constantCoeff (p := p) (R := S))).ne_zero

theorem isUnitCoeff_3 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {w : WittVector p S} (hw : IsUnit w) :
    IsUnit (w.coeff 0) :=
  hw.map (WittVector.constantCoeff (p := p) (R := S))

theorem mvPolynomialIdentity_303 {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (v : ι) :
    polynomialAlgebraicNumbers c x (MvPolynomial.X (Sum.inr v)) = x v := by
  show MvPolynomial.eval₂ _ _ (MvPolynomial.X _) = _
  rw [MvPolynomial.eval₂_X]
  rfl

theorem arithmeticCondition_154 : ArithmeticCondition_413 := by
  intro getDInProof_3 epInProof_5 δ n
  obtain ⟨isAdicCompleteIdeal_2, hCNotMemAdjoin⟩ := getDInProof_3 δ n
  refine ⟨isAdicCompleteIdeal_2, ?_⟩
  intro γ σ ν η ζ φ _ _ 𝒜 infinitePlaceInProof k M N f D' b c p _ Ω _ _ _ x r Q₀ R hn hW mulRightInProof hcert infinitePlaceHcert_2 hR1 hR2Impl hform hD' hr
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (ResidueGeometry.PrimeFieldClosure p) Ω).injective p
  set up := (MvPolynomial.rename (R := ℤ) (Sum.map (id : γ → γ) (toLexIdentity (σ := σ) (ν := ν) (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom
  set x' : σ ⊕ ν → WittVector p Ω := x ∘ toLexIdentity
  have hcomp : (polynomialAlgebraicNumbers c x).comp up = polynomialAlgebraicNumbers c x' := renameIdentity_13 c x toLexIdentity
  have aevalEqEvalEval : ∀ (P : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) (t : WittVector p Ω),
      (P.map up).eval₂ (polynomialAlgebraicNumbers c x) t = subInProof_4 c x' t P := by
    intro P t
    rw [eval₂_map, hcomp]
    rfl
  have smoothCurve_4 : (mvPolynomialInProof_151 𝒜 δ f).W = 𝒜.W.map up := rfl
  have hGetDIdentity : ∀ i, (mvPolynomialInProof_151 𝒜 δ f).idealMvPolynomial i = (𝒜.idealMvPolynomial (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have hSubmoduleFrameIdentity : ∀ i, (mvPolynomialInProof_151 𝒜 δ f).polynomialMvPolynomial i = (𝒜.polynomialMvPolynomial (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have hGetDIdentity_2 : ∀ i, (mvPolynomialInProof_151 𝒜 δ f).zzImpl i = (𝒜.zzImpl (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have hboundInProof : ∀ j, (mvPolynomialInProof_151 𝒜 δ f).y j = (𝒜.y (f.getD 𝒜.inf) j).map up := fun _ => rfl
  have nthInProof : (mvPolynomialInProof_151 𝒜 δ f).be = (𝒜.be (f.getD 𝒜.inf)).map up := rfl
  have hDx : polynomialAlgebraicNumbers c x (mvPolynomialInProof_151 𝒜 δ f).D = polynomialAlgebraicNumbers c x' 𝒜.D := by
    rw [← hcomp]
    rfl
  have hInrIdentity_9 : polynomialAlgebraicNumbers c x (mvPolynomialInProof_151 𝒜 δ f).β = x (evalEqUniv f (.inr (.inr 1))) := mvPolynomialIdentity_303 c x _
  have hunit : IsUnit (polynomialAlgebraicNumbers c x D') := WittVector.isUnit_of_coeff_zero_ne_zero _ hD'
  obtain ⟨hValuationEqOne, hHcertWittVector_2, hHcertWittVector_3, hHcertWittVector⟩ := (hcert (WittVector p Ω) (polynomialAlgebraicNumbers c x)).1 hunit
  have hIsUnitIdentity : IsUnit (polynomialAlgebraicNumbers c x' 𝒜.D) := hDx ▸ hValuationEqOne
  have roots : ∀ P : (WittVector p Ω)[X], P.Monic → P.Separable →
      ∃ Θ : Fin P.natDegree → WittVector p Ω, P = ∏ i, (X - C (Θ i)) ∧ Function.Injective Θ := by
    intro P hP hs
    obtain ⟨Θ, h, hinj⟩ := epInProof_5 p Ω P hP hs.map
    exact ⟨Θ, h, fun i j hij => hinj (congrArg (fun w : WittVector p Ω => w.coeff 0) hij)⟩
  have hMonicEqPolynomial_2 : ((mvPolynomialInProof_151 𝒜 δ f).W.map (polynomialAlgebraicNumbers c x)).Monic := by
    rw [smoothCurve_4]
    exact (𝒜.monic.1.map up).map _
  have hMonicEqBy_2 : ∀ i, (((mvPolynomialInProof_151 𝒜 δ f).idealMvPolynomial i).map (polynomialAlgebraicNumbers c x)).Monic := by
    intro i
    rw [hGetDIdentity]
    exact ((𝒜.monic.2 _ i).map up).map _
  obtain ⟨Θ, hΘ, hIsIntegralIdentity_15⟩ := roots _ hMonicEqPolynomial_2 hHcertWittVector_3
  choose ρ hρ integrableInProof_22 using fun i => roots _ (hMonicEqBy_2 i) (hHcertWittVector i)
  have hNatDegreeIdentity_12 : ((mvPolynomialInProof_151 𝒜 δ f).W.map (polynomialAlgebraicNumbers c x)).natDegree = 𝒜.W.natDegree := by
    rw [smoothCurve_4, (𝒜.monic.1.map up).natDegree_map, 𝒜.monic.1.natDegree_map]
  have hNatDegreeEqGetD : ∀ i, (((mvPolynomialInProof_151 𝒜 δ f).idealMvPolynomial i).map (polynomialAlgebraicNumbers c x)).natDegree = (𝒜.idealMvPolynomial (f.getD 𝒜.inf) i).natDegree := by
    intro i
    rw [hGetDIdentity, ((𝒜.monic.2 _ i).map up).natDegree_map, (𝒜.monic.2 _ i).natDegree_map]
  have : Nonempty (Fin ((mvPolynomialInProof_151 𝒜 δ f).W.map (polynomialAlgebraicNumbers c x)).natDegree) := ⟨⟨0, by rw [hNatDegreeIdentity_12]; exact hW⟩⟩
  have hEp : ∀ a, subInProof_4 c x' (Θ a) 𝒜.W = 0 := by
    intro a
    have h0 : ((mvPolynomialInProof_151 𝒜 δ f).W.map (polynomialAlgebraicNumbers c x)).eval (Θ a) = 0 := by
      rw [hΘ, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)
    rw [eval_map, smoothCurve_4, aevalEqEvalEval] at h0
    exact h0
  have hs : ∀ i a, ∃ s, ((mvPolynomialInProof_151 𝒜 δ f).polynomialMvPolynomial i).eval₂ (polynomialAlgebraicNumbers c x) (Θ a) = ρ i s := by
    intro i a
    have h0 : (((mvPolynomialInProof_151 𝒜 δ f).idealMvPolynomial i).map (polynomialAlgebraicNumbers c x)).eval (((mvPolynomialInProof_151 𝒜 δ f).polynomialMvPolynomial i).eval₂ (polynomialAlgebraicNumbers c x) (Θ a)) = 0 := by
      rw [eval_map, hGetDIdentity, hSubmoduleFrameIdentity, aevalEqEvalEval, aevalEqEvalEval]
      exact (infinitePlaceHcert_2 (WittVector p Ω) x' (Θ a) hIsUnitIdentity (hEp a)).2 _ i
    rw [hρ i, eval_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨s, -, hs⟩ := h0
    exact ⟨s, by simpa [sub_eq_zero] using hs⟩
  choose s hs using hs
  let S : (mvPolynomialInProof_151 𝒜 δ f).InjInjectivePadicValNatData (polynomialAlgebraicNumbers c x) (Fin ((mvPolynomialInProof_151 𝒜 δ f).W.map (polynomialAlgebraicNumbers c x)).natDegree)
      (fun i => Fin (((mvPolynomialInProof_151 𝒜 δ f).idealMvPolynomial i).map (polynomialAlgebraicNumbers c x)).natDegree) :=
    { Θ := Θ, ρ := ρ, s := s, inj := ⟨hIsIntegralIdentity_15, integrableInProof_22⟩, oneLtLog := ⟨hΘ, hρ⟩, polynomialMvPolynomial := hs }
  obtain ⟨T, r', hElimIdentity_2, hok, hr', hrange⟩ := ((hcert (WittVector p Ω) (polynomialAlgebraicNumbers c x)).2 _ _ S).2 hunit
  obtain ⟨hTs, hEp_4, hPowBound_72, submoduleMatrix_216, hEqInProof_37⟩ := hElimIdentity_2
  have hrrImpl : r' = r := funext fun a => (hunit.pow N).mul_left_cancel ((hr' a).trans (hr a).symm)
  have idealSpan_48 : T.formsImpl ⊆ Set.range r := by
    rw [← hrrImpl, hrange]
  have hCoeffDistinct_4 : T.vp.coeff 0 ≠ 0 := by
    rw [hEp_4]
    exact coeffNeZero_2 hHcertWittVector_2
  have hcard : ∀ i, Fintype.card (Fin (((mvPolynomialInProof_151 𝒜 δ f).idealMvPolynomial i).map (polynomialAlgebraicNumbers c x)).natDegree) ≤ δ := by
    intro i
    rw [Fintype.card_fin, hNatDegreeEqGetD]
    exact mulRightInProof i
  have hmainImpl : ∀ a, ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀ = (T.be a).coeff 0 ^ p ^ (n - 1) *
      ev (ResidueGeometry.PrimeFieldClosure p) _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0))
        fun i => T.z i (T.s i a)) R := by
    intro a
    refine hform Ω x' (Θ a) (fun j => (T.y j a).coeff 0) (fun i => T.z i (T.s i a)) ((T.be a).coeff 0)
      (isUnitCoeff_3 hIsUnitIdentity) (fun j _ => by rw [hEp a]) ?_ ?_ ?_
    · intro j
      have h := (hEqInProof_37 a).2.2 j
      rw [hDx, hboundInProof, aevalEqEvalEval] at h
      rw [← WittVector.mul_coeff_zero]
      exact congrArg (fun w : WittVector p Ω => w.coeff 0) h
    · intro i
      have e : polynomialAlgebraicNumbers c x' 𝒜.D * T.z i (T.s i a) =
          subInProof_4 c x' (subInProof_4 c x' (Θ a) (𝒜.polynomialMvPolynomial (f.getD 𝒜.inf) i)) (𝒜.zzImpl (f.getD 𝒜.inf) i) := by
        have h := (submoduleMatrix_216 i (T.s i a)).2.2
        rw [hDx] at h
        rw [h, hTs]
        show ((mvPolynomialInProof_151 𝒜 δ f).zzImpl i).eval₂ (polynomialAlgebraicNumbers c x) (ρ i (s i a)) = _
        rw [← hs i a, hGetDIdentity_2, hSubmoduleFrameIdentity, aevalEqEvalEval, aevalEqEvalEval]
      exact fun j _ => by rw [e]
    · have h := (hEqInProof_37 a).2.1
      rw [hDx, nthInProof, aevalEqEvalEval] at h
      rw [← WittVector.mul_coeff_zero]
      exact congrArg (fun w : WittVector p Ω => w.coeff 0) h
  obtain ⟨c₁, hc₁, hc₀⟩ := hCNotMemAdjoin p (ResidueGeometry.PrimeFieldClosure p) Ω infinitePlaceInProof k η ζ _ (Fin M) _ T r
    (ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀) R hn hcard hok hCoeffDistinct_4 idealSpan_48 hR1 hR2Impl hmainImpl
  obtain ⟨R', hR', rfl⟩ := Submodule.mem_map.1 hc₁
  refine ⟨R', hR', ?_⟩
  rw [hc₀, hPowBound_72, hInrIdentity_9]
  rfl

end Arithmetic.WittVectorMethod.Loc
