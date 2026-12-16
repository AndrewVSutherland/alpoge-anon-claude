module
public import P.SmallPlaneModels.ChartEquations.FinsuppEqAdd
public import P.SmallPlaneModels.BranchClasses.FinInf
public import P.SmallPlaneModels.BranchClasses.Small

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

variable {R : Type} [CommRing R] (ν : ProjectiveVarietiesCondition_2 R) {s : BasisBranchData} {ψ φ : Type}

structure SubgroupZModOnePointZModPairAddData.SizePolyCentreClassesData {κ : Type} (L : SubgroupZModOnePointZModPairAddData κ R) (n : ℕ) : Prop where
  kerEqIdeal : ν.finsuppEqAdd.size L.G ≤ n
  poly : ν.starRingEndEqPadicAlgCl.size L.π ≤ n
  centre : ν.size L.b ≤ n
  radius : ν.size L.ρ ≤ n
  elimBranch : ν.size L.numInProof ≤ n
  denom : ν.starRingEndEqPadicAlgCl.size L.D ≤ n
  num : ∀ c, ν.finsuppEqAdd.size (L.num c) ≤ n
  weight : ∀ c, L.wt c ≤ n

structure NumData.SizePolyCentreClassesData {κ : Type} {N : ℕ} (t : NumData κ N R) (n : ℕ) : Prop where
  eqn : ∀ c, ν.finsuppEqAdd.size (t.χ c) ≤ n
  trace : ∀ γ, ν.starRingEndEqPadicAlgCl.size (t.τ γ) ≤ n

structure CoreBranchComputableGtBranchData.SizePolyCentreClassesData (t : CoreBranchComputableGtBranchData s R) (n : ℕ) : Prop where
  core : ∀ l, ν.size (t.core l) ≤ n
  branch : ∀ l, ν.size (t.branch l) ≤ n
  left : ∀ k a c, ν.size (t.left k a c) ≤ n
  U : ν.size t.U ≤ n
  hSizeLeN : ν.size t.hSizeLeN ≤ n
  q : ν.size t.q ≤ n
  computableGt_4 : ν.size t.computableGt_4 ≤ n
  polynomialMvPolynomial_7 : ∀ η, ν.finsuppEqAdd.size (t.polynomialMvPolynomial_7 η) ≤ n
  denom : ∀ η, ν.starRingEndEqPadicAlgCl.size (t.denom η) ≤ n
  hSizeLeN_5 : ∀ η, ν.starRingEndEqPadicAlgCl.size (t.hSizeLeN_5 η) ≤ n
  hNBound_2 : ∀ η, t.hNBound_2 η ≤ n

structure PadicValNatData.SizePolyCentreClassesData (t : PadicValNatData s φ R) (n : ℕ) : Prop where
  scale : ∀ f c, ν.size (t.scale f c) ≤ n
  table : ∀ f η, (t.table f η).SizePolyCentreClassesData ν n

structure ModelMvPolynomialDualIsHomogeneous.SizePolyCentreClassesData (P : ModelMvPolynomialDualIsHomogeneous R) (n : ℕ) : Prop where
  num : ν.finsuppEqAdd.size P.num ≤ n
  den : ν.finsuppEqAdd.size P.den ≤ n
  hSizeLeN_2 : ν.finsuppEqAdd.size P.hSizeLeN_2 ≤ n
  hSizeLeN_3 : ν.finsuppEqAdd.size P.hSizeLeN_3 ≤ n
  poly : ν.starRingEndEqPadicAlgCl.size P.n ≤ n
  hSizeLeN_4 : ν.starRingEndEqPadicAlgCl.size P.hSizeLeN_4 ≤ n
  hNBound_2 : P.hNBound_2 ≤ n
  inverse : ν.starRingEndEqPadicAlgCl.size P.a ≤ n
  eqn : ν.finsuppEqAdd.size P.χ ≤ n
  lcInv : ν.size P.lcInv ≤ n

structure BaseClassesClassesData.SizePolyCentreClassesData (t : BaseClassesClassesData s φ R) (n : ℕ) : Prop where
  base : t.base.SizePolyCentreClassesData ν n
  classes : t.classes.SizePolyCentreClassesData ν n
  quotient : ∀ f a, ν.size (t.θ f a) ≤ n
  matrix : ∀ f a, ν.size (t.M f a) ≤ n

structure BaseClassesPairLcInvData.SizePolyCentreClassesData (t : BaseClassesPairLcInvData s ψ φ R) (n : ℕ) : Prop where
  base : t.base.SizePolyCentreClassesData ν n
  classes : t.classes.SizePolyCentreClassesData ν n
  pair : ∀ f, (t.pair f).SizePolyCentreClassesData ν n
  part : ∀ f k l, ν.size (t.part f k l) ≤ n
  hPartEqSmall : ∀ f k l, ν.size (t.hPartEqSmall f k l) ≤ n

variable {ν} {m n : ℕ}

theorem SubgroupZModOnePointZModPairAddData.SizePolyCentreClassesData.mono {κ : Type} {L : SubgroupZModOnePointZModPairAddData κ R} (h : L.SizePolyCentreClassesData ν m) (hm : m ≤ n) : L.SizePolyCentreClassesData ν n :=
  ⟨h.kerEqIdeal.trans hm, h.poly.trans hm, h.centre.trans hm, h.radius.trans hm, h.elimBranch.trans hm,
    h.denom.trans hm, fun c => (h.num c).trans hm, fun c => (h.weight c).trans hm⟩

theorem NumData.SizePolyCentreClassesData.mono {κ : Type} {N : ℕ} {t : NumData κ N R} (h : t.SizePolyCentreClassesData ν m) (hm : m ≤ n) :
    t.SizePolyCentreClassesData ν n :=
  ⟨fun c => (h.eqn c).trans hm, fun γ => (h.trace γ).trans hm⟩

theorem CoreBranchComputableGtBranchData.SizePolyCentreClassesData.mono {t : CoreBranchComputableGtBranchData s R} (h : t.SizePolyCentreClassesData ν m) (hm : m ≤ n) : t.SizePolyCentreClassesData ν n :=
  ⟨fun l => (h.core l).trans hm, fun l => (h.branch l).trans hm, fun k a c => (h.left k a c).trans hm,
    h.U.trans hm, h.hSizeLeN.trans hm, h.q.trans hm, h.computableGt_4.trans hm, fun η => (h.polynomialMvPolynomial_7 η).trans hm,
    fun η => (h.denom η).trans hm, fun η => (h.hSizeLeN_5 η).trans hm, fun η => (h.hNBound_2 η).trans hm⟩

theorem PadicValNatData.SizePolyCentreClassesData.mono {t : PadicValNatData s φ R} (h : t.SizePolyCentreClassesData ν m) (hm : m ≤ n) : t.SizePolyCentreClassesData ν n :=
  ⟨fun f c => (h.scale f c).trans hm, fun f η => (h.table f η).mono hm⟩

theorem ModelMvPolynomialDualIsHomogeneous.SizePolyCentreClassesData.mono {P : ModelMvPolynomialDualIsHomogeneous R} (h : P.SizePolyCentreClassesData ν m) (hm : m ≤ n) : P.SizePolyCentreClassesData ν n :=
  ⟨h.num.trans hm, h.den.trans hm, h.hSizeLeN_2.trans hm, h.hSizeLeN_3.trans hm, h.poly.trans hm,
    h.hSizeLeN_4.trans hm, h.hNBound_2.trans hm, h.inverse.trans hm, h.eqn.trans hm, h.lcInv.trans hm⟩

theorem BaseClassesClassesData.SizePolyCentreClassesData.mono {t : BaseClassesClassesData s φ R} (h : t.SizePolyCentreClassesData ν m) (hm : m ≤ n) : t.SizePolyCentreClassesData ν n :=
  ⟨h.base.mono hm, h.classes.mono hm, fun f a => (h.quotient f a).trans hm, fun f a => (h.matrix f a).trans hm⟩

theorem BaseClassesPairLcInvData.SizePolyCentreClassesData.mono {t : BaseClassesPairLcInvData s ψ φ R} (h : t.SizePolyCentreClassesData ν m) (hm : m ≤ n) : t.SizePolyCentreClassesData ν n :=
  ⟨h.base.mono hm, h.classes.mono hm, fun f => (h.pair f).mono hm, fun f k l => (h.part f k l).trans hm,
    fun f k l => (h.hPartEqSmall f k l).trans hm⟩

end Arithmetic.CurveReduction
