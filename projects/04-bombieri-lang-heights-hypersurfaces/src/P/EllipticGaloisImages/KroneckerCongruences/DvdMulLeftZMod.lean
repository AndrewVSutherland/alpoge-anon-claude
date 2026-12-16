module
public import P.EllipticGaloisImages.KroneckerCongruences.ZModNeMvPolynomial
public import P.EllipticGaloisImages.KroneckerCongruences.ZModNeMvPolynomial2
public import P.EllipticGaloisImages.KroneckerCongruences.MvPolynomialRename

@[expose] public section
namespace Corollaries

open UpperHalfPlane
open scoped MatrixGroups

private theorem subringGt_22 (hE : PrimeZModCondition) (k : Fin 3) (p : ℕ) [Fact p.Prime]
    {v : Fin 2 → ZMod p} (hvImpl : v ≠ 0) :
    CorollariesCondition_10 p (subringInProof_6 p).toAddSubgroup fun τ => periodPair_16 k p v τ := by
  obtain ⟨β, hβ, h⟩ := hE k p v hvImpl
  exact ⟨p, β, hβ, h⟩

private theorem zModNeZero_25 {p l : ℕ} [Fact p.Prime] (hl : l.Prime) (hlpImpl : l ≠ p) :
    (l : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  exact hlpImpl ((Nat.prime_dvd_prime_iff_eq Fact.out hl).1 h).symm

private theorem zModNeZero_37 {p l : ℕ} [Fact p.Prime] (hl : l.Prime) (hlpImpl : l ≠ p)
    {a : Fin 2 → ZMod p} (ha : a ≠ 0) :
    ((matrixInProof_134 l none).map ((↑) : ℤ → ZMod p)).mulVec a ≠ 0 := by
  intro h
  apply ha
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [matrixInProof_134, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  have hl' := zModNeZero_25 (p := p) hl hlpImpl
  funext i
  fin_cases i
  · simpa [hl'] using h0
  · simpa using h1

private theorem subringToAddSubgroup (hE : PrimeZModCondition) (k : Fin 3) (p l : ℕ)
    [Fact p.Prime] (hl : l.Prime) (hlpImpl : l ≠ p) :
    CoeffCondition_8 p (subringInProof_6 p).toAddSubgroup fun τ =>
      MvPolynomial.X none - ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
          MvPolynomial.X (some a) * MvPolynomial.C (periodPair_16 k p
            (((matrixInProof_134 l none).map ((↑) : ℤ → ZMod p)).mulVec a) (ofComplexInProof l none τ)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine (toAddSubgroupGtMvPolynomial _).intermediateFieldGt (CoeffCondition_8.mprInProof _ fun a ha => ?_)
  have ha : a ≠ 0 := (Finset.mem_filter.1 ha).2
  exact CoeffCondition_8.mul hp (fun x hx y hy => (subringInProof_6 p).mul_mem hx hy)
    (toAddSubgroupGtMvPolynomial _) (mvPolynomialGt_6 ((subringGt_22 hE k p
      (zModNeZero_37 hl hlpImpl ha)).ofComplexGt hl.pos))

private theorem zModNeMvPolynomial_3 (hE : PrimeZModCondition) (k : Fin 3) (p l : ℕ)
    [Fact p.Prime] (hl : l.Prime) (hlpImpl : l ≠ p) :
    CoeffCondition_8 p (subringInProof_6 p).toAddSubgroup fun τ =>
      MvPolynomial.X none ^ l - ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
          MvPolynomial.X (some a) ^ l * MvPolynomial.C (periodPair_16 k p ((l : ZMod p) • a) τ) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine ((toAddSubgroupGtMvPolynomial _).pow hp l).intermediateFieldGt (CoeffCondition_8.mprInProof _ fun a ha => ?_)
  have ha : a ≠ 0 := (Finset.mem_filter.1 ha).2
  exact CoeffCondition_8.mul hp (fun x hx y hy => (subringInProof_6 p).mul_mem hx hy)
    ((toAddSubgroupGtMvPolynomial _).pow hp l)
    (mvPolynomialGt_6 (subringGt_22 hE k p
      (smul_ne_zero (zModNeZero_25 hl hlpImpl) ha)))

private theorem subringGt_24 (hW : PrimeZModCondition_2) (hE : PrimeZModCondition) (hG : PrimeZModCondition_5)
    (k : Fin 3) (p l : ℕ) [Fact p.Prime] (hl : l.Prime) (hlpImpl : l ≠ p) :
    CoeffCondition_8 p (addSubgroupInProof_11 (subringInProof_6 p) l) fun τ => mvPolynomialZMod_2 k p l τ := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hI : ∀ x ∈ subringInProof_6 p, ∀ y ∈ addSubgroupInProof_11 (subringInProof_6 p) l,
      x * y ∈ addSubgroupInProof_11 (subringInProof_6 p) l := fun x hx y hy => mulMembership_12 hx hy
  have key := ((zModNeMvPolynomial_2 hE hG k p l hl hlpImpl).mul' hp hI
    (zModNeMvPolynomial_3 hE k p l hl hlpImpl)).add
    ((subringToAddSubgroup hE k p l hl hlpImpl).mul hp hI
      (zModNeMvPolynomial hW hE hG k p l hl hlpImpl))
  convert key using 2 with τ
  simp only [mvPolynomialZMod_2, Fintype.prod_option, periodPair_16]
  ring

theorem dvdMulLeftZMod (hW : PrimeZModCondition_2) (hE : PrimeZModCondition) (hG : PrimeZModCondition_5) :
    PrimeMvPolynomialCondition_6 := by
  intro k p l _ hl hOneBound_36
  have hlpImpl : l ≠ p := by
    rintro rfl
    exact hOneBound_36 (dvd_mul_left l 6)
  refine ⟨mvPolynomialRename_12 hW k p l hl, fun m g => ?_⟩
  have hdetImpl : (g.1.map ((↑) : ℤ → ZMod p)).det ≠ 0 := by
    rw [show (g.1.map ((↑) : ℤ → ZMod p)).det = 1 from
      (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g).2]
    exact one_ne_zero
  have hinj : Function.Injective
      (Option.map ((g.1.map ((↑) : ℤ → ZMod p)).mulVec ·)) :=
    Option.map_injective (Matrix.mulVec_injective_of_det_ne_zero hdetImpl)
  have h := (subringGt_24 hW hE hG k p l hl hlpImpl).rename hinj m
  obtain ⟨A, β, hβ, hexpImpl⟩ := h
  refine ⟨A, β, fun n => hβ n, ?_⟩
  simpa only [mvPolynomialRename_12 hW k p l hl] using hexpImpl

end Corollaries
