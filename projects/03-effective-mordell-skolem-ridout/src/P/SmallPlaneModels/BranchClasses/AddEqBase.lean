module
public import P.SmallPlaneModels.BranchClasses.Subfield2
public import P.SmallPlaneModels.BranchClasses.TableEvalRingHom
public import P.SmallPlaneModels.BranchClasses.ClassesBase

@[expose] public section

noncomputable section

open ArithmeticProofFramework AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField Module Arithmetic.CurveReduction.TruncatedWittVectorCarrier
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {s : BasisBranchData} {ψ φ A : Type} [CommRing A] {t : BaseClassesPairLcInvData s ψ φ A} {c : PivotSecondPowerLcInvData s ψ φ}

theorem BaseClassesPairLcInvData.LeadingDenominatorCondition.depthMemSubmodule_3 (h : t.LeadingDenominatorCondition c) (hT : LogConditionLeafData) (p : ℕ) [Fact p.Prime] (f : φ)
    {i j : Fin s.β.r} (hij : i ≠ j) :
    (fun x : IsPointWittVectorCondition p A => (depthInProof_2 p (t.small c f) ^ p) x *
      RootParFinrankBoundJacData.powerSeriesCoeff p (x (t.base.valueImpl j) - x (t.base.valueImpl i))) ∈ submoduleInProof_17 p (t.cardLeN c (.inr f)) (2 * p) := by
  have hfunImpl : (fun x : IsPointWittVectorCondition p A => (depthInProof_2 p (t.small c f) ^ p) x *
      RootParFinrankBoundJacData.powerSeriesCoeff p (x (t.base.valueImpl j) - x (t.base.valueImpl i))) =
      ((c.lower f i j : ResidueGeometry.PrimeFieldClosure p) - c.raise f i j) • depthInProof_5 p (t.small c f) +
        depthInProof_2 p (t.hPartEqSmall f i j) ^ p * depthInProof_5 p (t.part f i j) := by
    funext x
    have hu : (x (t.small c f)).coeff 0 ≠ 0 := by
      intro h0
      have h1 := congrArg (fun w => w.coeff 0) (congrArg x (h.smallEqOne f))
      simp [map_mul, WittVector.mul_coeff_zero, h0] at h1
    have key := hT.leafInProof_5 p (ResidueGeometry.PrimeFieldClosure p) (x (t.small c f)) (x (t.part f i j)) (x (t.hPartEqSmall f i j))
      (x (t.base.valueImpl j) - x (t.base.valueImpl i)) (c.raise f i j) (c.lower f i j) hu
      (by rw [← map_sub, ← map_pow, ← map_mul, ← map_pow, ← map_mul, h.part f i j hij])
      (by rw [← map_mul, h.hPartEqSmall f i j hij])
    simp only [Pi.pow_apply, depthEqCoeff, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, depthInProof_5, smul_eq_mul]
    rw [key]
  rw [hfunImpl]
  have hs : t.small c f ∈ t.cardLeN c (.inr f) := Set.mem_insert _ _
  have hp : t.part f i j ∈ t.cardLeN c (.inr f) := Set.mem_insert_of_mem _ (Or.inl (Or.inr ⟨(i, j), rfl⟩))
  have hc : t.hPartEqSmall f i j ∈ t.cardLeN c (.inr f) := Set.mem_insert_of_mem _ (Or.inr ⟨(i, j), rfl⟩)
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (monotoneInProof_3 subset_rfl (by omega) (depthMemSubmodule_2 hs))) ?_
  exact monotoneInProof_3 subset_rfl (by omega)
    (mulMemAdd (powMemMul (depthMemSubmodule hc) p) (depthMemSubmodule_2 hp))

private theorem gMemSubmodule_4 {p : ℕ} [Fact p.Prime] {Z Z' : Set A} (hZImpl : Z ⊆ Z') {n : ℕ}
    {G : (SubfieldCarrier p A)[X]} (hG : G ∈ RootParFinrankBoundJacData.submoduleInProof_121 (elimInProof_12 p Z) n) : G ∈ RootParFinrankBoundJacData.submoduleInProof_121 (elimInProof_12 p Z') n := by
  intro l
  exact ⟨fun hl => monotoneInProof_3 hZImpl le_rfl ((hG l).1 hl), (hG l).2⟩

private theorem powIdentity_21 {ι M : Type} [Fintype ι] [DecidableEq ι] [CommMonoid M] (F : ι → M) (a b : ι)
    (m : ℕ) : ∏ l, F l ^ (Pi.single a m + Pi.single b 1 : ι → ℕ) l = F a ^ m * F b := by
  simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  rw [Finset.prod_eq_single a (fun l _ hl => by rw [Pi.single_eq_of_ne hl, pow_zero]) (by simp),
    Finset.prod_eq_single b (fun l _ hl => by rw [Pi.single_eq_of_ne hl, pow_zero]) (by simp)]
  simp

private theorem finsuppIdentity_7 {ι : Type} [Fintype ι] [DecidableEq ι] (a b : ι) (m : ℕ) :
    ∑ l, (Pi.single a m + Pi.single b 1 : ι → ℕ) l = m + 1 := by
  simp [Finset.sum_add_distrib]
theorem BaseClassesPairLcInvData.LeadingDenominatorCondition.baseMemSubmodule [Finite φ] (h : t.LeadingDenominatorCondition c) (hT : LogConditionLeafData) :
    ∃ k : ℕ, ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (f : φ) (i j : BranchCarrier s.σ.g) (m : ℕ),
      i.1.1 * m + j.1.1 = p + 1 → ∀ C : ∀ x : IsPointWittVectorCondition p A, CoreCommRingAlgebraCoreData t.base x,
        depthInProof_2 p (t.small c f) ^ p *
          depthInProof_2 p (t.classes.scale f (.inl i) ^ m * t.classes.scale f (.inl j)) *
          (fun x => (C x).subfieldInProof_25 i j m) ∈ submoduleInProof_17 p (t.cardLeN c (.inr f)) (k * p) := by
  classical
  obtain ⟨D, hD⟩ := PadicValNatData.LeadingDenominatorCondition.submoduleEqAeval h.base h.classes
  refine ⟨s.σ.irredInProof * s.β.d + 20 * Fintype.card (Fin s.β.r) ^ 2 + 3 + 4 * D + 1,
    fun p _ hkp f i j m hm C => ?_⟩
  have hp : s.σ.irredInProof * s.β.d < p := by omega
  have hMemIccIdentity : 4 ≤ i.1.1 := (Finset.mem_Icc.1 i.1.2).1
  have hmp : m ≤ p + 1 := by nlinarith
  have hs : t.small c f ∈ t.cardLeN c (.inr f) := Set.mem_insert _ _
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
    have hpowImpl := powMemMul (depthMemSubmodule (p := p) hs) p
    rw [mul_one] at hpowImpl
    exact hpowImpl
  have hchart : ∀ (T : Finset (Fin s.β.r)) (i' j' : Fin s.β.r), RootParFinrankBoundJacData.EtaleCoordinates (c.setInProof f) T i' j' →
      ∃ G ∈ RootParFinrankBoundJacData.submoduleInProof_121 (elimInProof_12 p (t.cardLeN c (.inr f))) (D * (m + 2)), ∀ x : IsPointWittVectorCondition p A,
        (C x).subfieldInProof_83 (sc x (.inl i) ^ m * sc x (.inl j)) i j m *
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
    obtain ⟨Q, hQ, hQeq⟩ := hD p f (.inr v) (c.hInrMemLines f v hc) (Pi.single (.inl i) m + Pi.single (.inl j) 1)
    rw [finsuppIdentity_7] at hQ
    refine ⟨Q, gMemSubmodule_4 hclImpl hQ, fun x => ?_⟩
    have hQx := hQeq x (C x).aevalEqAlgebraMap
    rw [powIdentity_21] at hQx
    exact (C x).subfieldEqAeval_2 h.base (sc x) hm v hQx rfl rfl
  have key := hT.leafInProof_3 p (ResidueGeometry.PrimeFieldClosure p) (Fin s.β.r) (IsPointWittVectorCondition p A) (elimInProof_12 p (t.cardLeN c (.inr f)))
    (fun l x => x (t.base.valueImpl l)) (fun x => (ResidueGeometry.PrimeFieldClosure p)⟮(C x).adjoinSimple⟯)
    (fun x => AdjoinSimple.gen (ResidueGeometry.PrimeFieldClosure p) (C x).adjoinSimple)
    (fun x => (C x).subfieldInProof_83 (sc x (.inl i) ^ m * sc x (.inl j)) i j m) res
    (depthInProof_2 p (t.small c f) ^ p) (c.setInProof f) (D * (m + 2)) hinj hres infinitePlaceInProof_41 hubImpl
    (fun i' j' hij => h.depthMemSubmodule_3 hT p f hij) hchart Finset.univ c.root (c.powDvdIdeal f)
  have heq : depthInProof_2 p (t.small c f) ^ p *
      depthInProof_2 p (t.classes.scale f (.inl i) ^ m * t.classes.scale f (.inl j)) *
        (fun x => (C x).subfieldInProof_25 i j m) = fun x => (depthInProof_2 p (t.small c f) ^ p) x *
          ∑ l ∈ Finset.univ, res x ((x (t.base.valueImpl l)).coeff 0)
            ((C x).subfieldInProof_83 (sc x (.inl i) ^ m * sc x (.inl j)) i j m *
              aeval (AdjoinSimple.gen (ResidueGeometry.PrimeFieldClosure p) (C x).adjoinSimple)
                (RootParFinrankBoundJacData.coeffDep p (x (t.base.valueImpl l)) - RootParFinrankBoundJacData.coeffDep p (x (t.base.valueImpl c.root)))) := by
    funext x
    rw [Pi.mul_apply, Pi.mul_apply, mul_assoc]
    congr 1
    have hu : depthInProof_2 p (t.classes.scale f (.inl i) ^ m * t.classes.scale f (.inl j)) x =
        sc x (.inl i) ^ m * sc x (.inl j) := by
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

theorem BaseClassesPairLcInvData.LeadingDenominatorCondition.addEqBase [Finite φ] (h : t.LeadingDenominatorCondition c) (hT : LogConditionLeafData) :
    ∃ k : ℕ, ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (f : φ) (j : BranchCarrier s.σ.g) (m : ℕ),
      4 * (8 * s.σ.g - 8) < j.1.1 → 4 * (8 * s.σ.g - 8) * m + j.1.1 = p + 1 →
      ∀ C : ∀ x : IsPointWittVectorCondition p A, CoreCommRingAlgebraCoreData t.base x, ∃ r ∈ submoduleInProof_17 p (t.cardLeN c (.inr f)) (k * p),
        (fun x => (C x).subfieldInProof_25 c.twoLePivot j m) = depthInProof_2 p (t.finInf c (.inr f)) ^ p * r := by
  classical
  obtain ⟨k₀, hk₀⟩ := h.baseMemSubmodule hT
  refine ⟨k₀ + 16 * (8 * s.σ.g - 8) + c.A + 3, fun p _ hkp f j m hj hm C => ?_⟩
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
