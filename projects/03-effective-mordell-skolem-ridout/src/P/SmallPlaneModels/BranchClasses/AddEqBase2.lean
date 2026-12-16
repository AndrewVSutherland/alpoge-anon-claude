module
public import P.SmallPlaneModels.BranchClasses.SubmoduleEqAeval
public import P.SmallPlaneModels.BranchClasses.AddEqBase
import all P.SmallPlaneModels.BranchClasses.AddEqBase

@[expose] public section

noncomputable section

open ArithmeticProofFramework AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField Module Arithmetic.CurveReduction.TruncatedWittVectorCarrier Arithmetic.V.EffectiveForm
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {s : BasisBranchData} {ψ φ A : Type} [CommRing A] {t : BaseClassesPairLcInvData s ψ φ A} {c : PivotSecondPowerLcInvData s ψ φ}
  {G : ℕ → ℕ} (hG : ValuationCondition G) {i b : ℕ}
include hG

theorem BaseClassesPairLcInvData.LeadingDenominatorCondition.baseMemSubmodule_2 (h : t.LeadingDenominatorCondition c) (hT : LogConditionLeafData) (hs : s.SizePolyCentreClassesData (G^[i] b))
    (hdegImpl : t.SizePolyCentreClassesData (sizeSizeZero A) (G^[i] b)) :
    ∃ k ≤ G^[i + 15] b, ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (f : φ) (j j' : BranchCarrier s.σ.g) (m : ℕ),
      j.1.1 * m + j'.1.1 = p + 1 → ∀ C : ∀ x : IsPointWittVectorCondition p A, CoreCommRingAlgebraCoreData t.base x,
        depthInProof_2 p (t.small c f) ^ p *
          depthInProof_2 p (t.classes.scale f (.inl j) ^ m * t.classes.scale f (.inl j')) *
          (fun x => (C x).subfieldInProof_25 j j' m) ∈ submoduleInProof_17 p (t.cardLeN c (.inr f)) (k * p) := by
  classical
  obtain ⟨D, hDle, hD⟩ := PadicValNatData.LeadingDenominatorCondition.submoduleEqAeval_2 hG h.base h.classes hdegImpl.classes
  have hr : Fintype.card (Fin s.β.r) ≤ G^[i] b := by rw [Fintype.card_fin]; exact hs.branch.values
  have hpd : s.σ.irredInProof * s.β.d ≤ G^[i + 4] b :=
    hG.mulLeMax (hs.model.powBoundInProof_39 hG) (hG.up hs.branch.degree (by omega))
  have hsq : 20 * Fintype.card (Fin s.β.r) ^ 2 ≤ G^[i + 4] b := by
    have h2 : Fintype.card (Fin s.β.r) ^ 2 ≤ G^[i + 3] b := by rw [sq]; exact hG.up (hG.mulLeMax hr hr) (by omega)
    exact hG.mulLeMax (hG.subalgebraBound (i := i + 1) (by norm_num)) h2
  have hPowEqSubalgebraBound : 4 * D ≤ G^[i + 6] b := hG.mulLeMax (hG.subalgebraBound (i := i + 3) (by norm_num)) hDle
  have hk : s.σ.irredInProof * s.β.d + 20 * Fintype.card (Fin s.β.r) ^ 2 + 3 + 4 * D + 1 ≤ G^[i + 15] b := by
    have e1 := hG.add_memInProof hpd hsq
    have e2 := hG.add_memInProof e1 (hG.subalgebraBound (i := i + 3) (by norm_num : 3 ≤ 1000))
    have e3Impl := hG.add_memInProof e2 (hG.up hPowEqSubalgebraBound (by omega))
    exact hG.up (hG.succLeCastSucc e3Impl) (by omega)
  refine ⟨s.σ.irredInProof * s.β.d + 20 * Fintype.card (Fin s.β.r) ^ 2 + 3 + 4 * D + 1, hk,
    fun p _ hkp f j₁ j₂ m hm C => ?_⟩
  have hp : s.σ.irredInProof * s.β.d < p := by omega
  have hMemIccIdentity : 4 ≤ j₁.1.1 := (Finset.mem_Icc.1 j₁.1.2).1
  have hmp : m ≤ p + 1 := by nlinarith
  have hsmImpl : t.small c f ∈ t.cardLeN c (.inr f) := Set.mem_insert _ _
  have hclImpl : t.classes.cardLeN c.toLinesBranchData t.base f ⊆ t.cardLeN c (.inr f) := fun z hz =>
    Set.mem_insert_of_mem _ (Or.inl (Or.inl (Or.inl hz)))
  choose res hres hSLeUniv using fun x => resIdentity_30 (k := ResidueGeometry.PrimeFieldClosure p)
    (CoreCommRingAlgebraCoreData.subfieldInProof_68 (C x) h.base)
  set sc : IsPointWittVectorCondition p A → BranchCarrierCarrier s.σ.g → ResidueGeometry.PrimeFieldClosure p := fun x => (t.classes.toFunAdditive x.existsPresheafStalk).scale f
  have hinj : ∀ x : IsPointWittVectorCondition p A, Function.Injective fun l => (x (t.base.valueImpl l)).coeff 0 := fun x =>
    ((h.base.map x.existsPresheafStalk).coreBranch (C x).aevalEqAlgebraMap).injective
  have infinitePlaceInProof_41 : ∀ q ∈ c.setInProof f,
      (fun x : IsPointWittVectorCondition p A => RootParFinrankBoundJacData.arithmeticInProof_24 (fun l => (x (t.base.valueImpl l)).coeff 0) q) ∈
        (elimInProof_12 p (t.cardLeN c (.inr f))).level 1 := by
    intro q hq
    have he : (fun x : IsPointWittVectorCondition p A => RootParFinrankBoundJacData.arithmeticInProof_24 (fun l => (x (t.base.valueImpl l)).coeff 0) q) =
        depthInProof_2 p (t.base.matrixIdentity_3 q) := by
      funext x
      have e := CoreBranchComputableGtBranchData.aevalIdentity_65 (h.base.map x.existsPresheafStalk).branch (c.ne_of_mem f q hq)
      rw [CoreBranchComputableGtBranchData.matrixIdentityIdentity_9] at e
      exact e.symm
    rw [he]
    exact depthMemSubmodule (Set.mem_insert_of_mem _ (Or.inl (Or.inl (Or.inr ⟨q, hq, rfl⟩))))
  have hubImpl : depthInProof_2 p (t.small c f) ^ p ∈ (elimInProof_12 p (t.cardLeN c (.inr f))).level p := by
    have hpowImpl := powMemMul (depthMemSubmodule (p := p) hsmImpl) p
    rw [mul_one] at hpowImpl
    exact hpowImpl
  have hchart : ∀ (T : Finset (Fin s.β.r)) (i' j' : Fin s.β.r), RootParFinrankBoundJacData.EtaleCoordinates (c.setInProof f) T i' j' →
      ∃ G ∈ RootParFinrankBoundJacData.submoduleInProof_121 (elimInProof_12 p (t.cardLeN c (.inr f))) (D * (m + 2)), ∀ x : IsPointWittVectorCondition p A,
        (C x).subfieldInProof_83 (sc x (.inl j₁) ^ m * sc x (.inl j₂)) j₁ j₂ m *
            algebraMap (ResidueGeometry.PrimeFieldClosure p) (ResidueGeometry.PrimeFieldClosure p)⟮(C x).adjoinSimple⟯
              ((x (t.base.valueImpl j')).coeff 0 - (x (t.base.valueImpl i')).coeff 0) ^ (p + 1) *
            aeval ((AdjoinSimple.gen (ResidueGeometry.PrimeFieldClosure p) (C x).adjoinSimple -
                algebraMap (ResidueGeometry.PrimeFieldClosure p) (ResidueGeometry.PrimeFieldClosure p)⟮(C x).adjoinSimple⟯ ((x (t.base.valueImpl i')).coeff 0)) /
                algebraMap (ResidueGeometry.PrimeFieldClosure p) (ResidueGeometry.PrimeFieldClosure p)⟮(C x).adjoinSimple⟯
                  ((x (t.base.valueImpl j')).coeff 0 - (x (t.base.valueImpl i')).coeff 0))
              (RootParFinrankBoundJacData.mvPolynomialWittVector_6 (RootParFinrankBoundJacData.arithmeticInProof_24 fun l => (x (t.base.valueImpl l)).coeff 0) T i' j') ^ (p + 1) =
          aeval ((AdjoinSimple.gen (ResidueGeometry.PrimeFieldClosure p) (C x).adjoinSimple -
                algebraMap (ResidueGeometry.PrimeFieldClosure p) (ResidueGeometry.PrimeFieldClosure p)⟮(C x).adjoinSimple⟯ ((x (t.base.valueImpl i')).coeff 0)) /
                algebraMap (ResidueGeometry.PrimeFieldClosure p) (ResidueGeometry.PrimeFieldClosure p)⟮(C x).adjoinSimple⟯
                  ((x (t.base.valueImpl j')).coeff 0 - (x (t.base.valueImpl i')).coeff 0))
            (G.map (Pi.evalRingHom (fun _ => ResidueGeometry.PrimeFieldClosure p) x)) := by
    intro T i' j' hc
    let v : ArithmeticCarrier_5 (Fin s.β.r) := ⟨(T, i', j'), hc.1, hc.2.1, hc.2.2.1⟩
    obtain ⟨Q, hQ, hQeq⟩ := hD p f (.inr v) (c.hInrMemLines f v hc) (Pi.single (.inl j₁) m + Pi.single (.inl j₂) 1)
    rw [finsuppIdentity_7] at hQ
    refine ⟨Q, gMemSubmodule_4 hclImpl hQ, fun x => ?_⟩
    have hQx := hQeq x (C x).aevalEqAlgebraMap
    rw [powIdentity_21] at hQx
    exact (C x).subfieldEqAeval_2 h.base (sc x) hm v hQx rfl rfl
  have key := hT.leafInProof_3 p (ResidueGeometry.PrimeFieldClosure p) (Fin s.β.r) (IsPointWittVectorCondition p A) (elimInProof_12 p (t.cardLeN c (.inr f)))
    (fun l x => x (t.base.valueImpl l)) (fun x => (ResidueGeometry.PrimeFieldClosure p)⟮(C x).adjoinSimple⟯)
    (fun x => AdjoinSimple.gen (ResidueGeometry.PrimeFieldClosure p) (C x).adjoinSimple)
    (fun x => (C x).subfieldInProof_83 (sc x (.inl j₁) ^ m * sc x (.inl j₂)) j₁ j₂ m) res
    (depthInProof_2 p (t.small c f) ^ p) (c.setInProof f) (D * (m + 2)) hinj hres infinitePlaceInProof_41 hubImpl
    (fun i' j' hij => h.depthMemSubmodule_3 hT p f hij) hchart Finset.univ c.root (c.powDvdIdeal f)
  have heq : depthInProof_2 p (t.small c f) ^ p *
      depthInProof_2 p (t.classes.scale f (.inl j₁) ^ m * t.classes.scale f (.inl j₂)) *
        (fun x => (C x).subfieldInProof_25 j₁ j₂ m) = fun x => (depthInProof_2 p (t.small c f) ^ p) x *
          ∑ l ∈ Finset.univ, res x ((x (t.base.valueImpl l)).coeff 0)
            ((C x).subfieldInProof_83 (sc x (.inl j₁) ^ m * sc x (.inl j₂)) j₁ j₂ m *
              aeval (AdjoinSimple.gen (ResidueGeometry.PrimeFieldClosure p) (C x).adjoinSimple)
                (RootParFinrankBoundJacData.coeffDep p (x (t.base.valueImpl l)) - RootParFinrankBoundJacData.coeffDep p (x (t.base.valueImpl c.root)))) := by
    funext x
    rw [Pi.mul_apply, Pi.mul_apply, mul_assoc]
    congr 1
    have hu : depthInProof_2 p (t.classes.scale f (.inl j₁) ^ m * t.classes.scale f (.inl j₂)) x =
        sc x (.inl j₁) ^ m * sc x (.inl j₂) := by
      change x.existsPresheafStalk _ = _
      rw [map_mul, map_pow]
      rfl
    rw [hu]
    exact (C x).subfieldEqRes h.base hp (hSLeUniv x) _ hm c.root
  rw [heq]
  refine monotoneInProof_3 subset_rfl ?_ key
  have h1 : D * (m + 2) ≤ 4 * D * p := by
    have hm2Impl : m + 2 ≤ 4 * p := by omega
    calc D * (m + 2) ≤ D * (4 * p) := Nat.mul_le_mul_left D hm2Impl
      _ = 4 * D * p := by ring
  have h2 : (20 * Fintype.card (Fin s.β.r) ^ 2 + 3) * p + 4 * D * p ≤
      (s.σ.irredInProof * s.β.d + 20 * Fintype.card (Fin s.β.r) ^ 2 + 3 + 4 * D + 1) * p := by
    rw [← add_mul]
    exact Nat.mul_le_mul_right p (by omega)
  omega

theorem BaseClassesPairLcInvData.LeadingDenominatorCondition.addEqBase_2 (h : t.LeadingDenominatorCondition c) (hT : LogConditionLeafData) (hs : s.SizePolyCentreClassesData (G^[i] b))
    (hc : c.SizePolyCentreClassesData (G^[i] b)) (hdegImpl : t.SizePolyCentreClassesData (sizeSizeZero A) (G^[i] b)) :
    ∃ k ≤ G^[i + 20] b, ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (f : φ) (j : BranchCarrier s.σ.g) (m : ℕ),
      4 * (8 * s.σ.g - 8) < j.1.1 → 4 * (8 * s.σ.g - 8) * m + j.1.1 = p + 1 →
      ∀ C : ∀ x : IsPointWittVectorCondition p A, CoreCommRingAlgebraCoreData t.base x, ∃ r ∈ submoduleInProof_17 p (t.cardLeN c (.inr f)) (k * p),
        (fun x => (C x).subfieldInProof_25 c.twoLePivot j m) = depthInProof_2 p (t.finInf c (.inr f)) ^ p * r := by
  classical
  obtain ⟨k₀, hFinrankIdentity_29, hk₀⟩ := h.baseMemSubmodule_2 hG hT hs hdegImpl
  have hSubDepLtOne : 16 * (8 * s.σ.g - 8) ≤ G^[i + 4] b :=
    hG.mulLeMax (hG.subalgebraBound (i := i + 1) (by norm_num)) (mulLePow_19 hG hs.model.genusImpl)
  have hk : k₀ + 16 * (8 * s.σ.g - 8) + c.A + 3 ≤ G^[i + 20] b := by
    have e1 := hG.add_memInProof hFinrankIdentity_29 (hG.up hSubDepLtOne (by omega))
    have e2 := hG.add_memInProof e1 (hG.up hc.toAlgebraSubtype (by omega))
    exact hG.up (hG.add_memInProof e2 (hG.subalgebraBound (i := i + 15) (by norm_num : 3 ≤ 1000))) (by omega)
  refine ⟨k₀ + 16 * (8 * s.σ.g - 8) + c.A + 3, hk, fun p _ hkp f j m hj hm C => ?_⟩
  have hjle : j.1.1 ≤ 8 * (8 * s.σ.g - 8) + 2 := (Finset.mem_Icc.1 j.1.2).2
  have hS := hk₀ p (by omega) f c.twoLePivot j m hm C
  rw [h.updateInverse f, h.hLe_32 f j hj] at hS
  set N := (8 * s.σ.g - 8) * m with hN
  have hm' : 4 * N + j.1.1 = p + 1 := by rw [hN, ← mul_assoc]; exact hm
  set e := c.ε f
  set r' := 8 * N - c.A - p
  have hsum : 8 * N = p + r' + c.A := by omega
  have hDegreeOfNeZero : t.base.computableGt_4 ^ e ∈ t.cardLeN c (.inr f) :=
    Set.mem_insert_of_mem _ (Or.inl (Or.inl (Or.inl (Set.mem_insert _ _))))
  refine ⟨depthInProof_2 p (t.base.computableGt_4 ^ e) ^ r' * (depthInProof_2 p (t.small c f) ^ p *
    depthInProof_2 p ((t.base.q ^ (8 * (8 * s.σ.g - 8) * e)) ^ m * t.base.computableGt_4 ^ (c.A * e)) *
      fun x => (C x).subfieldInProof_25 c.twoLePivot j m), ?_, ?_⟩
  · have h1 := mulMemAdd (powMemMul (depthMemSubmodule (p := p) hDegreeOfNeZero) r') hS
    refine monotoneInProof_3 subset_rfl ?_ h1
    have hr3Impl : r' ≤ 3 * p := by omega
    nlinarith
  · have hu : depthInProof_2 p (t.small c f) * depthInProof_2 p (t.baseInProof_7 c f) = 1 := by
      rw [← map_mul, h.smallEqOne, map_one]
    have hq : depthInProof_2 p t.base.q * depthInProof_2 p t.base.computableGt_4 = 1 := by
      rw [← map_mul, h.base.hComputableGtEqOne, map_one]
    have hexpImpl : 8 * (8 * s.σ.g - 8) * e * m = e * (p + r' + c.A) := by rw [← hsum, hN]; ring
    simp only [BaseClassesPairLcInvData.finInf, map_mul, map_pow, ← pow_mul, hexpImpl]
    calc (fun x => (C x).subfieldInProof_25 c.twoLePivot j m) =
        (depthInProof_2 p (t.small c f) * depthInProof_2 p (t.baseInProof_7 c f)) ^ p *
          (depthInProof_2 p t.base.q * depthInProof_2 p t.base.computableGt_4) ^ (e * (p + r' + c.A)) *
            fun x => (C x).subfieldInProof_25 c.twoLePivot j m := by rw [hu, hq, one_pow, one_pow, one_mul, one_mul]
      _ = _ := by ring

end Arithmetic.CurveReduction
