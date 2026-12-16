import P.FixedDegreeWittMethod.WittCoordinateIdeals.PrimeCharPCondition

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

private def genMemSupport {K A σ : Type} [Field K] [CommRing A] [Algebra K A] (L : A →ₗ[K] K)
    (G : MvPolynomial σ A) : MvPolynomial σ K :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange L L.map_zero G.coeff)

private theorem coeffIdentity_182 {K A σ : Type} [Field K] [CommRing A] [Algebra K A]
    (L : A →ₗ[K] K) (G : MvPolynomial σ A) (b : σ →₀ ℕ) :
    (genMemSupport L G).coeff b = L (G.coeff b) := rfl

private theorem aevalIdentity_264 {K A σ τ : Type} [Field K] [CommRing A] [Algebra K A]
    (q : σ → MvPolynomial τ ℤ) (L : A →ₗ[K] K) (G : MvPolynomial σ A) (c : τ →₀ ℕ) :
    (aeval (fun v => map (Int.castRingHom K) (q v))
        (genMemSupport L G)).coeff c =
      L ((aeval (fun v => map (Int.castRingHom A) (q v)) G).coeff c) := by
  classical
  induction G using MvPolynomial.induction_on' with
  | monomial γ g =>
    have hs : genMemSupport L (monomial γ g) = monomial γ (L g) := by
      ext b
      rw [coeffIdentity_182, coeff_monomial, coeff_monomial]
      split_ifs <;> simp
    have hp : ∀ (R : Type) [CommRing R],
        (γ.prod fun i k => (map (Int.castRingHom R) (q i)) ^ k) =
          map (Int.castRingHom R) (γ.prod fun i k => q i ^ k) := by
      intro R _
      simp [map_finsuppProd]
    rw [hs, aeval_monomial, aeval_monomial, hp K, hp A, algebraMap_eq, algebraMap_eq,
      coeff_C_mul, coeff_C_mul, coeff_map, coeff_map, eq_intCast, eq_intCast, mul_comm g,
      ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, mul_comm]
  | add f g hf hg =>
    have hs : genMemSupport L (f + g) = genMemSupport L f + genMemSupport L g := by
      ext b
      simp only [coeffIdentity_182, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
    rw [hs, map_add, map_add]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg, map_add]

private theorem wittVectorIdentity_123 {R ι : Type} [CommRing R] (p m : ℕ) [Fact p.Prime] (a : ι → ℕ)
    (l : ι) :
    (a l : WittVector p (idealMvPowerSeries R fun _ : ι => m + 1)) + aevalIdentity p (fun _ : ι => m + 1) R l =
      WittVector.map (MvPolynomial.map (Int.castRingHom R))
        ((a l : WittVector p (idealMvPowerSeries ℤ fun _ : ι => m + 1)) + aevalIdentity p (fun _ : ι => m + 1) ℤ l) := by
  rw [map_add, map_natCast]
  congr 1
  refine WittVector.ext fun n => ?_
  simp only [aevalIdentity, Order.lt_add_one_iff, WittVector.coeff_mk, WittVector.map_coeff]
  split_ifs
  · exact (map_X _ _).symm
  · simp

private def wittVectorAevalIdentity_7 {ι : Type} (p m : ℕ) [Fact p.Prime] (a : ι → ℕ)
    (v : elimInr fun _ : ι => m + 1) : idealMvPowerSeries ℤ fun _ : ι => m + 1 :=
  ((a v.1.1 : WittVector p (idealMvPowerSeries ℤ fun _ : ι => m + 1)) + aevalIdentity p (fun _ : ι => m + 1) ℤ v.1.1).coeff
    v.1.2

private theorem wittVectorEqAeval {R ι : Type} [CommRing R] (p m : ℕ) [Fact p.Prime] (a : ι → ℕ)
    (G : idealMvPowerSeries R fun _ : ι => m + 1) :
    ev R _ (fun l => (a l : WittVector p (idealMvPowerSeries R fun _ : ι => m + 1)) + aevalIdentity p _ R l) G =
      aeval (fun v => map (Int.castRingHom R) (wittVectorAevalIdentity_7 p m a v)) G := by
  simp only [ev, wittVectorIdentity_123 (R := R), WittVector.map_coeff]
  rfl

theorem existsDualMapEqBotOfNotMem : PrimeCharPCondition_65 := by
  intro hPeriodPair supportedInProof_2 p _ m B d K A ι _ _ _ _ _ Z G hB hd hlowImpl hspecInProof γ
  by_contra hγ
  obtain ⟨L, hL, hZImpl⟩ := Z.exists_dual_map_eq_bot_of_notMem hγ inferInstance
  have hLogDerivIdealSheafIterateLePow : ∀ z ∈ Z, L z = 0 := fun z hz => by
    have : L z ∈ Z.map L := Submodule.mem_map_of_mem hz
    rwa [hZImpl, Submodule.mem_bot] at this
  let f : idealMvPowerSeries K fun _ : ι => m + 1 := genMemSupport L G
  have hcoeff : ∀ b, f.coeff b = L (G.coeff b) := coeffIdentity_182 L G
  have key := hPeriodPair supportedInProof_2 p m B d K ι f hB hd ?_ ?_
  · exact hL (by rw [← hcoeff, key]; simp)
  · intro b hb
    apply hlowImpl
    intro hKMemSpan
    exact (mem_support_iff.mp hb) (by rw [hcoeff, hLogDerivIdealSheafIterateLePow _ hKMemSpan])
  · intro a ha c hc
    apply hspecInProof a ha c
    intro submoduleMatrix_215
    rw [mem_support_iff, wittVectorEqAeval, aevalIdentity_264, ← wittVectorEqAeval] at hc
    exact hc (hLogDerivIdealSheafIterateLePow _ submoduleMatrix_215)

end Arithmetic.FixedDegree
