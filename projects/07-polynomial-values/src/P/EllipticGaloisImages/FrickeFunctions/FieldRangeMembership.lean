module
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.RealCondition
public import P.EllipticGaloisImages.FrickeFunctions.PrimeZModCondition
public import P.EllipticGaloisImages.FrickeFunctions.ExistsOfFiniteSubring
public import P.EllipticGaloisImages.FrickeFunctions.LinearIndependentLeSubmodule
public import P.EllipticGaloisImages.FrickeFunctions.MonicEqZero
public import P.EllipticGaloisImages.FrickeFunctions.YMemF
public import P.EllipticGaloisImages.FrickeFunctions.ZModIdentity
public import P.EllipticGaloisImages.FrickeFunctions.Isomorphic

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private abbrev ZModCarrier_5 (p : ℕ) : Type := {v : Fin 2 → ZMod p // v ≠ 0} × Fin 3

private theorem zModNeZero_9 {p : ℕ} (g : SL(2, ℤ)) {v : Fin 2 → ZMod p} (hvImpl : v ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec v ≠ 0 := by
  intro h
  apply hvImpl
  have hdetImpl : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    have := (Int.castRingHom (ZMod p)).map_det g.1
    rw [g.2, map_one] at this
    exact this.symm
  calc v = ((g.1.map ((↑) : ℤ → ZMod p)).adjugate * g.1.map ((↑) : ℤ → ZMod p)).mulVec v := by
        rw [Matrix.adjugate_mul, hdetImpl, one_smul, Matrix.one_mulVec]
    _ = 0 := by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

private noncomputable instance ZModCarrier_5.instMulActionInProof_2 (p : ℕ) :
    MulAction SL(2, ℤ) (ZModCarrier_5 p) where
  smul g a := (⟨(g.1.map ((↑) : ℤ → ZMod p)).mulVec a.1.1, zModNeZero_9 g a.1.2⟩, a.2)
  one_smul a := by
    refine Prod.ext (Subtype.ext ?_) rfl
    change ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec a.1.1 = a.1.1
    simp
  mul_smul g h a := by
    refine Prod.ext (Subtype.ext ?_) rfl
    change ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec a.1.1 =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec a.1.1)
    rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
    congr 1
    exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

private noncomputable def periodPair_17 (p : ℕ) (a : ZModCarrier_5 p) (τ : ℍ) : ℂ :=
  (corollariesInProof_2 a.2 p : ℂ) * periodPair_2 a.2 p a.1.1 τ

private theorem zModEqPeriodPair (p : ℕ) (g : SL(2, ℤ)) (a : ZModCarrier_5 p) (τ : ℍ) :
    periodPair_17 p (g • a) τ =
      (corollariesInProof_2 a.2 p : ℂ) * periodPair_2 a.2 p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec a.1.1) τ :=
  rfl

private theorem SummableExpCondition.subringGt_9 {p : ℕ} [Fact p.Prime] {A : ℕ} {f : ℍ → ℂ}
    {φ : ℕ → ℂ} (hφ : ∀ n, φ n ∈ subringInProof_6 p) (hf : SummableExpCondition p A f φ) (B : ℕ) :
    ∃ β : ℕ → subringInProof_6 p, SummableExpCondition p (A + B) f fun n => (β n : ℂ) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine ⟨fun n => ⟨if B ≤ n then φ (n - B) else 0, ?_⟩, hf.shift B⟩
  split_ifs
  · exact hφ _
  · exact zero_mem _

private theorem isIntegralInProof_52 (F : Subfield ℂ) {z : ℂ} {P : Polynomial ℂ}
    (hP : P.Monic) (hc : ∀ i, P.coeff i ∈ F) (hz : P.eval z = 0) : IsIntegral F z := by
  have hl : P ∈ Polynomial.lifts F.subtype := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    exact fun n => ⟨⟨_, hc n⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hP
  refine ⟨q, hqm, ?_⟩
  change q.eval₂ F.subtype z = 0
  rw [← Polynomial.eval_map, hq, hz]

theorem RedAlgebraMapMapAlgebraMapOnFunData.fieldRangeMembership (withTopInProof_4 : SubringMulActionCondition) (formalMultilinearSeries_3 : CorollariesCondition_7) (fieldRangeInProof_4 : PrimeZModCondition_2)
    (cardCondition_61 : PrimeZModCondition) (iSupConstZero : PrimeZModCondition_3) (hJImpl : CorollariesCondition) (fieldRangeInProof_3 : PeriodPairCondition)
    (hF : PeriodPairLatticeCondition) {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → subringInProof_6 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → subringInProof_6 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} {L : Type} [Field L] (ι : L →+* ℂ)
    (hp : 1000 ≤ p)
    (hcyc : ∀ x ∈ subringInProof_6 p, x ∈ ι.fieldRange) (τ : ℍ) (hj : modularFormDiscriminant τ ∈ ι.fieldRange)
    (hw : ∀ k v, v ≠ 0 → periodPair_2 k p v τ ∈ ι.fieldRange) (hL : RedAlgebraMapMapAlgebraMapOnFunData t N A r b β n m R)
    (i : Fin r) : b i τ ∈ ι.fieldRange := by
  classical
  obtain ⟨T, hTfin, hHTfin, f, γ, c, hfc, -, -, hfe, hfi, -⟩ := hL.linearIndependentLeSubmodule
  have hexpImpl : ∀ a : T ⊕ ZModCarrier_5 p, ∃ β' : ℕ → subringInProof_6 p,
      SummableExpCondition p (A + p) (Sum.elim f (periodPair_17 p) a) fun k => (β' k : ℂ) := by
    rintro (a | w)
    · exact SummableExpCondition.subringGt_9 (fun k => (γ a k).2) (hfe a) p
    · obtain ⟨φ, hφ, hEqInProof_44⟩ := cardCondition_61 w.2 p w.1.1 w.1.2
      rw [add_comm]
      exact SummableExpCondition.subringGt_9 hφ hEqInProof_44 A
  choose β' hβ' using hexpImpl
  have hinv : ∀ (g : SL(2, ℤ)) a τ', Sum.elim f (periodPair_17 p) (g • a) (g • τ') =
      Sum.elim f (periodPair_17 p) a τ' := by
    rintro g (a | w) τ'
    · exact hfi g a τ'
    · change periodPair_17 p (g • w) (g • τ') = periodPair_17 p w τ'
      rw [zModEqPeriodPair, fieldRangeInProof_4]
      rfl
  let K := IntermediateField.adjoin ι.fieldRange
    (Set.range fun a : T ⊕ ZModCarrier_5 p => Sum.elim f (periodPair_17 p) a τ)
  have hFE : ι.fieldRange ≤ K.toSubfield := fun x hx => K.algebraMap_mem ⟨x, hx⟩
  have hdescInProof_2 : ∀ a, Sum.elim f (periodPair_17 p) a τ ∈ K.toSubfield := fun a =>
    IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
  have hint : ∀ a, IsIntegral ι.fieldRange (Sum.elim f (periodPair_17 p) a τ) := by
    intro a
    obtain ⟨P, hSubringGtMvPolynomial, hPc, hPe⟩ := monicEqZero_4 withTopInProof_4 (Sum.elim f (periodPair_17 p)) (A + p)
      (fun a => ⟨fun k => (β' a k : ℂ), fun k => (β' a k).2, hβ' a⟩) hinv ι.fieldRange hcyc τ hj a
    exact isIntegralInProof_52 _ hSubringGtMvPolynomial hPc hPe
  have : Algebra.IsAlgebraic ι.fieldRange K :=
    IntermediateField.isAlgebraic_adjoin (by rintro _ ⟨a, rfl⟩; exact hint a)
  have halg : ∀ z ∈ K.toSubfield, ∃ P : Polynomial ℂ, P ≠ 0 ∧ (∀ k, P.coeff k ∈ ι.fieldRange) ∧
      P.eval z = 0 := by
    intro z hz
    have hi : IsIntegral ι.fieldRange (⟨z, hz⟩ : K) :=
      (Algebra.IsAlgebraic.isAlgebraic _).isIntegral
    obtain ⟨q, hqm, hq⟩ := (IntermediateField.isIntegral_iff).1 hi
    refine ⟨q.map ι.fieldRange.subtype, (hqm.map _).ne_zero, fun k => ?_, ?_⟩
    · rw [Polynomial.coeff_map]
      exact (q.coeff k).2
    · rw [Polynomial.eval_map]
      exact hq
  have hEMembership : b i τ ∈ K.toSubfield := by
    rw [← hfc i]
    exact hdescInProof_2 (Sum.inl (c i))
  refine yMemF ι.fieldRange K.toSubfield hFE halg (b i τ) hEMembership fun s hs => ?_
  obtain ⟨g, hg⟩ := existsOfFiniteSubring withTopInProof_4 formalMultilinearSeries_3 (Sum.elim f (periodPair_17 p)) β' (A + p) hβ'
    hinv (RingEquiv.refl _) (Equiv.refl _) (fun _ _ => rfl) K.toSubfield
    (fun x hx => hFE (hcyc x hx)) s (fun x hx => hs x (hcyc x hx)) τ τ hdescInProof_2 (hFE hj)
    (hs _ hj).symm
  have hVDistinct_2 : ∀ (k : Fin 3) v, v ≠ 0 →
      periodPair_2 k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) τ = periodPair_2 k p v τ := by
    intro k v hvImpl
    have hmem : (corollariesInProof_2 k p : ℂ) *
        periodPair_2 k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) τ ∈ ι.fieldRange :=
      mul_mem (natCast_mem _ _) (hw k _ (zModNeZero_9 g hvImpl))
    have h3 : (corollariesInProof_2 k p : ℂ) * periodPair_2 k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) τ =
        (corollariesInProof_2 k p : ℂ) * periodPair_2 k p v τ :=
      (hs _ hmem).symm.trans (hg (Sum.inr (⟨v, hvImpl⟩, k)))
    refine mul_left_cancel₀ ?_ h3
    exact Nat.cast_ne_zero.2
      (pow_ne_zero _ (mul_ne_zero (by norm_num) (Fact.out : p.Prime).ne_zero))
  obtain ⟨γ', hSubMemIdeal_2, hSiegelIdentity⟩ := zModIdentity_51 fieldRangeInProof_4 iSupConstZero hJImpl fieldRangeInProof_3 hF hp τ g hVDistinct_2
  have h4 : f (g • c i) τ = b i τ := by
    calc f (g • c i) τ = f (g • c i) (g • g⁻¹ • τ) := by rw [smul_inv_smul]
      _ = f (c i) (g⁻¹ • τ) := hfi g (c i) _
      _ = b i (γ' • τ) := by rw [hfc, hSiegelIdentity]
      _ = b i τ := hL.level γ' i hSubMemIdeal_2 τ
  have he : (⟨b i τ, hEMembership⟩ : K.toSubfield) =
      ⟨Sum.elim f (periodPair_17 p) (g • Sum.inl (c i)) τ, hdescInProof_2 _⟩ :=
    Subtype.ext h4.symm
  rw [he, hg (Sum.inl (c i))]
  exact congrFun (hfc i) τ

end Corollaries
