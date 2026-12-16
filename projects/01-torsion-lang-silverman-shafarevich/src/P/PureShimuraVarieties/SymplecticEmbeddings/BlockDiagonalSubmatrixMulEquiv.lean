import P.PureShimuraVarieties.SymplecticEmbeddings.TransposeMulHT
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm
import P.PureShimuraVarieties.SymplecticEmbeddings.ToRSubmatrix

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.EquivOfCardEqBlockDiagonalNegTheory
open Matrix
open scoped Kronecker
open SiegelModularVarieties.MumfordTateBounds (snocLast)
open Fintype (card)

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem blockDiagonalEqMatrix_2 {R : Type} [CommRing R] {m n : Type} (A : Matrix m n R) :
    blockDiagonal (fun _ : κ => A) = A ⊗ₖ (1 : Matrix κ κ R) := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [blockDiagonal_apply, one_apply, mul_ite]

theorem submoduleEqBlockDiagonal {R : Type} [CommRing R] {μ m : Type} [Fintype μ] [DecidableEq μ] [Fintype m] [DecidableEq m]
    (e : μ ≃ m × κ) (A : Matrix m m R) : PureShimura.SymplecticEmbeddings.matrixIdentity_10 e R A = (blockDiagonal fun _ : κ => A).submatrix e e := by
  rw [PureShimura.SymplecticEmbeddings.detIdentity_8, blockDiagonalEqMatrix_2]

theorem submatrixIdentity_14 {R : Type} [Semiring R] {l m n o : Type} [Fintype m] (X : Matrix l m R) (Y : Matrix m n R)
    (c : o → n) : X * Y.submatrix id c = (X * Y).submatrix id c := submatrix_mul_equiv X Y id (Equiv.refl m) c

theorem submatrixIdentity_9 {R : Type} [Semiring R] {l m n o : Type} [Fintype m] (X : Matrix l m R) (Y : Matrix m n R)
    (r : o → l) : X.submatrix r id * Y = (X * Y).submatrix r id := submatrix_mul_equiv X Y r (Equiv.refl m) id

theorem submatrixIdentity_44 {R : Type} [Semiring R] {l m n o p : Type} [Fintype m] (X : Matrix l m R) (Y : Matrix m n R)
    (r : o → l) (c : p → n) : X.submatrix r id * Y.submatrix id c = (X * Y).submatrix r c :=
  submatrix_mul_equiv X Y r (Equiv.refl m) c

theorem blockDiagonalIdentity_11 {R : Type} [Ring R] {n o : Type} (a : Matrix ι n ℤ) (c : o → n × κ) :
    adjoinEqA R ((blockDiagonal fun _ : κ => a).submatrix id c) = (blockDiagonal fun _ : κ => adjoinEqA R a).submatrix id c := by
  ext; simp only [adjoinEqA, map_apply, submatrix_apply, blockDiagonal_apply, id]; split_ifs <;> simp

theorem pow (k : snocLast) (L : EvenAevalIdentityValuationData (subgroupRingAut k) ι) (hm : intermediateFieldMatrix k L) : intermediateFieldMatrix k (L.pow κ) := by
  obtain ⟨h, τ, E, φ, hh, hs, hE, hJImpl, hj, hρ⟩ := hm
  let ε : Fin (4 * card (ι × κ)) ≃ Fin h × κ :=
    Fintype.equivOfCardEq (by simp [Fintype.card_prod, hh, mul_assoc])
  obtain ⟨hs', hcx⟩ := PureShimura.SymplecticEmbeddings.matrixIdentityIdentity_4 ε hs
  refine ⟨_, PureShimura.SymplecticEmbeddings.matrixIdentity_10 ε ℂ τ, blockDiagonal fun _ : κ => E,
    fun i => (blockDiagonal fun _ : κ => φ i).submatrix id (PureShimura.SymplecticEmbeddings.eeImpl ε), rfl, hs', ?_, ?_, ?_, ?_⟩
  · rw [blockDiagonal_transpose]; simp only [hE]; exact blockDiagonal_neg _
  · rw [← PureShimura.SymplecticEmbeddings.matrixIdentityIdentity_10 ε ℚ, ← hJImpl, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [submoduleEqBlockDiagonal, blockDiagonalIdentity_11, transpose_submatrix, blockDiagonal_transpose, submatrixIdentity_9, submatrixIdentity_44]
    simp only [blockDiagonal_mul]
  · intro i
    have hp : (L.pow κ).j = blockDiagonal fun _ : κ => L.j := rfl
    dsimp only; rw [hp]
    rw [hcx, submoduleEqBlockDiagonal, blockDiagonalIdentity_11, Matrix.mul_neg, submatrix_mul_equiv, submatrixIdentity_14]
    simp only [← blockDiagonal_mul]
    have hk : (fun _ : κ => L.j * adjoinEqA ℝ (φ i)) = -(fun _ : κ => adjoinEqA ℝ (φ i) * SiegelModularVarieties.ofRealIdentity τ) :=
      funext fun _ => by rw [← hj i, Matrix.mul_neg]; rfl
    rw [hk, blockDiagonal_neg]; rfl
  · intro σ
    obtain ⟨u, ⟨u', hM, hr⟩, hu⟩ := hρ σ
    refine ⟨PureShimura.SymplecticEmbeddings.matrixIdentity_10 (PureShimura.SymplecticEmbeddings.eeImpl ε) subringZMod u, ⟨fun N => PureShimura.SymplecticEmbeddings.matrixIdentity_10 (PureShimura.SymplecticEmbeddings.eeImpl ε) ℤ (u' N),
      PureShimura.SymplecticEmbeddings.matrixIdentityGt_3 ε SiegelModularVarieties.coefficientNormInProof_2 hM, fun N => ?_⟩, fun i => ?_⟩
    · show (PureShimura.SymplecticEmbeddings.matrixIdentity_10 _ subringZMod u).map (fun x : subringZMod => x.1 N) = (PureShimura.SymplecticEmbeddings.matrixIdentity_10 _ ℤ (u' N)).map (Int.cast : ℤ → ZMod (N : ℕ))
      rw [PureShimura.SymplecticEmbeddings.matrixIdentityIdentity_5 (PureShimura.SymplecticEmbeddings.eeImpl ε) (fun x : subringZMod => x.1 N) rfl u, PureShimura.SymplecticEmbeddings.matrixIdentityIdentity_5 (PureShimura.SymplecticEmbeddings.eeImpl ε) _ Int.cast_zero (u' N)]
      exact congrArg (PureShimura.SymplecticEmbeddings.matrixIdentity_10 (PureShimura.SymplecticEmbeddings.eeImpl ε) (ZMod (N : ℕ))) (hr N)
    · have hp : (L.pow κ).ρ σ = blockDiagonal fun _ : κ => L.ρ σ := rfl
      dsimp only; rw [hp]
      rw [submoduleEqBlockDiagonal, blockDiagonalIdentity_11, submatrix_mul_equiv, submatrixIdentity_14]
      simp only [← blockDiagonal_mul, hu i]

end TorsionPoints.P.EquivOfCardEqBlockDiagonalNegTheory

theorem TorsionPoints.P.torsionPoints_20 (torsionPoints_4 : TorsionPoints.EvalDetLogCondition) : TorsionPoints.SnocLastCondition_2 := fun k _ _ _ _ _ _ L =>
  ⟨fun L' hi hm => TorsionPoints.P.EquivOfCardEqBlockDiagonalNegTheory.hTSubgroup torsionPoints_4 k L L' hi hm, TorsionPoints.P.EquivOfCardEqBlockDiagonalNegTheory.pow k L⟩
