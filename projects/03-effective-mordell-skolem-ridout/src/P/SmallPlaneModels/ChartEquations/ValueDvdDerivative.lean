module
public import P.SmallPlaneModels.FunctionFieldReduction.AevalAevalEqPow
public import P.SmallPlaneModels.AdmissibleFamilies.ValueNeZero
public import P.SmallPlaneModels.BranchClasses.BranchCore

@[expose] public section

noncomputable section

open NumberField Module Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

namespace SizeLeSizeAdmissibleAdmissibleData

variable {s : BasisBranchData} {d : ℕ} {Ω : Type} (V : SizeLeSizeAdmissibleAdmissibleData s d Ω)

theorem admissibleInProof_2 (o : Ω) : (V.X o).SpanEqSubmoduleSpanReductionData (V.J o) (V.e o) := (V.admissible o).toSpanEqSubmoduleSpanReductionData

theorem specIffMvPolynomial : ∃ G : s.σ.Γ → V.SubringCarrier[X][Y], (∀ c, (G c).Monic ∧ CoeffCondition_5 s.σ.irredInProof (G c)) ∧
    ∀ c o, (G c).map (mapRingHom (V.valueImpl o)) = (V.C o).G c := by
  choose G hG using fun c => existsSubringMonic (X := V.X) (J := V.J) (e := V.e) (la := V.normLePow c)
    s.σ.two_le V.admissibleInProof_2 (fun o => ⟨_, (V.C o).rangeInProof c⟩)
  exact ⟨G, fun c => ⟨(hG c).1, (hG c).2.1⟩,
    fun c o => ((hG c).2.2 o).fieldIdentity_2.isomorphicImpl ((V.C o).rangeInProof c).fieldIdentity_2⟩

theorem genEqAlgebraMap : ∃ t : ∀ o, (V.X o).F, (∀ o, t o ≠ 0) ∧ ∀ c j,
    MemBijectiveKerBoundedLaData V.X V.J V.e (V.normLePow s.σ.chartSize) 4 fun o => t o • arithmeticInProof_11 (V.e o) (V.normLePow c) j := by
  obtain ⟨t, ht, hb⟩ := existsLaHG (la := V.normLePow (s.σ.base 0)) (la' := V.normLePow (s.σ.base 1))
    s.σ.two_le V.admissibleInProof_2
    (fun o => ⟨_, _, (V.C o).rangeInProof _, (V.C o).rangeInProof _, (V.C o).covers⟩)
  refine ⟨t, ht, fun c j => ⟨fun o => ?_, ?_⟩⟩
  · refine Submodule.smul_mem _ _ ?_
    simp only [arithmeticInProof_11, arithmeticInProof_28]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [← nsmul_eq_mul]
    exact Submodule.smul_of_tower_mem _ _ ((V.admissibleInProof_2 o).span_eq ▸ Submodule.subset_span ⟨a, rfl⟩)
  · have e : (fun o => t o • arithmeticInProof_11 (V.e o) (V.normLePow c) j /
        derivationRatFunc (V.X o).F (V.X o).x (arithmeticInProof_6 (arithmeticInProof_11 (V.e o) (V.normLePow s.σ.chartSize))) ^ 4) =
        ∑ a, ((V.normLePow c j a : ℕ) : ∀ o, (V.X o).K) * fun o => t o • V.e o a /
          derivationRatFunc (V.X o).F (V.X o).x (arithmeticInProof_6 (arithmeticInProof_11 (V.e o) (V.normLePow s.σ.chartSize))) ^ 4 := by
      funext o
      simp only [arithmeticInProof_11, arithmeticInProof_28, Finset.smul_sum, Finset.sum_div, Finset.sum_apply, Pi.mul_apply,
        Pi.natCast_apply]
      exact Finset.sum_congr rfl fun a _ => by rw [← mul_smul_comm, mul_div_assoc]
    rw [e]
    exact Subring.sum_mem _ fun a _ => Subring.mul_mem _ (natCast_mem _ _) (hb a).bounded

theorem existsCoeffConditionMapRingHom {G : s.σ.Γ → V.SubringCarrier[X][Y]} (hG : ∀ c o, (G c).map (mapRingHom (V.valueImpl o)) = (V.C o).G c)
    {k : ℕ} (hk : 0 < k) {w : ∀ o, (V.X o).K} (hw : MemBijectiveKerBoundedLaData V.X V.J V.e (V.normLePow s.σ.chartSize) k w) :
    ∃ N : V.SubringCarrier[X][Y], CoeffCondition_5 (k * s.σ.irredInProof ^ 2) N ∧ ∀ o,
      (V.X o).DegreeLtDegreeCoeffConditionLaData ((V.C o).toAffinePoint_4 s.σ.chartSize) ((V.C o).toAffinePoint_5 s.σ.chartSize) ((V.C o).G s.σ.chartSize)
        k (w o) (N.map (mapRingHom (V.valueImpl o))) := by
  obtain ⟨N, -, hN, hN'⟩ := hw.mvPolynomialIdentity_29 s.σ.two_le V.admissibleInProof_2 (fun o => ⟨_, (V.C o).rangeInProof _⟩)
    (G' := G s.σ.chartSize) (fun o => by rw [hG]; exact (V.C o).rangeInProof _) hk
  refine ⟨N, hN, fun o => ?_⟩
  have := hN' o
  rwa [hG] at this

theorem algebraMapGt_25 {π : V.SubringCarrier[X]} (hπ : ∀ o, π.map (V.valueImpl o) = (V.C o).π) {a : Fin s.β.r → V.SubringCarrier}
    (ha : ∀ o i, V.valueImpl o (a i) = (V.C o).a i) :
    DPosEtaTopIrredData.InjectiveValuationSubringCondition (fun o => (algebraMap (V.X o).F (V.X o).existsCharZeroIsAlgClosed_2).comp (V.valueImpl o))
      (fun o => algebraMap (V.X o).K (V.X o).L ((V.C o).toAffinePoint_4 s.σ.chartSize)) π a := by
  intro o
  have logHeightLeFinrank : aeval (algebraMap (V.X o).K (V.X o).L ((V.C o).toAffinePoint_4 s.σ.chartSize))
      (π.map ((algebraMap (V.X o).F (V.X o).existsCharZeroIsAlgClosed_2).comp (V.valueImpl o))) =
      algebraMap (V.X o).K (V.X o).L (aeval ((V.C o).toAffinePoint_4 s.σ.chartSize) (V.C o).π) := by
    rw [← Polynomial.map_map, hπ, aeval_map_algebraMap, aeval_algebraMap_apply]
  have hai : ∀ i, ((algebraMap (V.X o).F (V.X o).existsCharZeroIsAlgClosed_2).comp (V.valueImpl o)) (a i) =
      algebraMap (V.X o).F (V.X o).existsCharZeroIsAlgClosed_2 ((V.C o).a i) := fun i => by rw [RingHom.comp_apply, ha]
  refine ⟨fun i j hij => (V.C o).injective ((algebraMap (V.X o).F (V.X o).existsCharZeroIsAlgClosed_2).injective (by
    simpa only [hai] using hij)), fun P hP hNeInProof => ?_⟩
  rw [logHeightLeFinrank] at hNeInProof ⊢
  exact (V.C o).branch _ rfl P hP fun i => by rw [← hai]; exact hNeInProof i

theorem valueDvdDerivative (b : CoreBranchComputableGtBranchData s V.SubringCarrier)
    (hG : ∀ c o, (b.kerEqIdeal c).map (mapRingHom (V.valueImpl o)) = (V.C o).G c)
    (hπ : ∀ o, (DPosEtaTopIrredData.monomialCoeff b.branch).map (V.valueImpl o) = (V.C o).π)
    (hbrImpl : DPosEtaTopIrredData.AnalyticOnNhdSubfieldCondition b.branch b.core) (η : s.ArithmeticCarrierCarrier) :
    ∃ (U : V.SubringCarrier[X][Y]) (D : V.SubringCarrier[X]), (∀ o, D.map (V.valueImpl o) ≠ 0) ∧ b.kerEqIdeal (s.opensInProof_2 η) ∣
      U * (derivative (b.kerEqIdeal (s.opensInProof_2 η)) ^ s.σ.irredInProof * Polynomial.C (derivative (b.mvPolynomialZMod η))) -
        Polynomial.C (D.comp (b.toAffinePoint_8 η)) := by
  have hρ : b.finrankExp_2 η * b.elimBranch η = 1 := by
    rcases η with c | v
    · simp [CoreBranchComputableGtBranchData.finrankExp_2, CoreBranchComputableGtBranchData.elimBranch]
    · exact hbrImpl.inverse _ _ v.2.1.symm
  have hn : 0 < s.σ.irredInProof := lt_of_lt_of_le (by norm_num) s.σ.twoLeUnfoldLe
  refine subringInProof_31.valueNeZero_78 (x := fun o => (V.C o).toAffinePoint_4 (s.opensInProof_2 η))
    (y := fun o => (V.C o).toAffinePoint_5 (s.opensInProof_2 η)) hn (s.valuePos_43 η) (b.subsingletonOrNontrivial_2 _)
    (fun o => by rw [hG]; exact ((V.C o).rangeInProof _).fieldIdentity_2) (b.subsingletonOrNontrivial_4 η) hρ _ fun o => ?_
  have hP := ((V.C o).rangeInProof (s.opensInProof_2 η)).lamNeZero.2.1
  rw [Polynomial.map_mul, Polynomial.map_pow, ← derivative_map, hG, map_mul, map_pow, Polynomial.map_C,
    aevalAeval_C]
  refine mul_ne_zero (pow_ne_zero _ hP) ?_
  rcases η with c | v
  · simp [CoreBranchComputableGtBranchData.mvPolynomialZMod]
  · have hInrIdentity_33 : (b.mvPolynomialZMod (.inr v)).map (V.valueImpl o) = (V.C o).π := hπ o
    rw [coe_mapRingHom, ← derivative_map, hInrIdentity_33]
    intro h0
    have hd : ((V.C o).π).natDegree = s.β.d := le_antisymm (V.C o).monic.2
      (le_natDegree_of_ne_zero (by rw [(V.C o).monic.1]; exact one_ne_zero))
    have hD : derivative (V.C o).π = 0 :=
      transcendental_iff.1 ((V.C o).transcendentalInProof_16 s.σ.chartSize) _ h0
    have := derivative_eq_zero.1 hD
    have := s.β.d_pos
    omega

end SizeLeSizeAdmissibleAdmissibleData

end Arithmetic.CurveReduction
