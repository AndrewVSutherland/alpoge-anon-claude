import Mathlib
import P.MixedShimuraVarieties.MixedShimuraBounds.SubmoduleCompletionCondition
import P.SiegelSubdomainBounds.MumfordTateBounds.SubmoduleContainsSpecialLinear
import P.PureShimuraBounds.ZariskiClosureBounds.AffineHeight

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixNatCastNatAbsTheory
open PureShimura PureShimura.L Matrix

theorem subgroupZMod_92 {n : ℕ} {U : CoeffConstantZeroCondition n} {X X' : ℕ} (h : AdelicGaloisAction.SubmoduleSpanCondition U X) (l : X ≤ X') : AdelicGaloisAction.SubmoduleSpanCondition U X' :=
  h.trans (Submodule.span_mono (by
    rintro _ ⟨m, a, rfl, b⟩
    exact ⟨m, a, rfl, fun i => (b i).trans (by exact_mod_cast l)⟩))

theorem powBoundInProof_1169 {R c : ℕ} (B : ContainsSpecialLinearImpl R) (hc : c ≤ A 3 R) : (A 1 R + 2) ^ c ≤ A 9 R := by
  have p : A 1 R + 2 ≤ A 3 R := by
    have h1 : A 1 R + 2 ≤ A 2 R := by
      rw [ValInvImpTheory.addEqAck (j := 1)]
      have := add_lt_ack 6 (A 1 R)
      omega
    exact h1.trans (ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by norm_num))
  exact (ValInvImpTheory.finrankEqSubmodule B p hc).trans (ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by norm_num))

theorem denEqM {n : ℕ} (r : Fin n → ℚ) (i : Fin n) :
    ∃ m : ℤ, ((∏ j, (r j).den : ℕ) : ℚ) * r i = m := by
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun j => (r j).den) (Finset.mem_univ i)
  refine ⟨k * (r i).num, ?_⟩
  rw [hk]
  push_cast
  rw [show ((r i).den : ℚ) * k * r i = k * (r i * (r i).den) by ring, Rat.mul_den_eq_num]

theorem comapIdentityOfRealHom : ContainsSpecialLinearMinpoly := by
  intro D R z hB hn hz hab
  have hComapIdentityIdentity_4 : MvPolynomialMatrixCondition ℂ R (comapIdentity z) := fun j => by
    have h0 : IsAlgebraicSubringCondition R (z j.1) := hz (j.1, ())
    exact PureShimuraBounds.K.OptMemAlgebraicClosureIffTheory.algebraMapIff_2 Complex.ofRealHom h0
  obtain ⟨hL, -⟩ := PureShimuraBounds.K.ForAllDataInProof.intermediateFieldSubalgebraGt_2 (Fin D.n) R {comapIdentity z} hB (by simpa using hn) (by
    rintro l rfl
    exact hComapIdentityIdentity_4)
  let TotalDegreeCondition : Set (MatrixMvPolynomialCondition D.n ℤ) := {a | (∀ i, |a i| ≤ (A 1 R : ℤ)) ∧ ∑ i, (a i : ℝ) * z i = 0}
  obtain ⟨T, hT⟩ : ∃ T : CoeffConstantZeroCondition D.n, ∀ w, w ∈ T ↔ ∀ a ∈ TotalDegreeCondition, zeroLocusGt a ⬝ᵥ w = 0 :=
    ⟨⨅ a ∈ TotalDegreeCondition, AdelicGaloisAction.FiniteDimensionalMatrixCondition.inlIdentity_2 (zeroLocusGt a), fun w => by simp only [Submodule.mem_iInf]; rfl⟩
  have hCutEqMin : AdelicGaloisAction.FiniteDimensionalMatrixCondition.CutOutInWeightImpl T (A 1 R) := ⟨TotalDegreeCondition, fun s hs i => hs.1 i, fun x =>
    (hT x).trans (forall₂_congr fun a _ => by rw [dotProduct_comm])⟩
  obtain ⟨c, hc, hk⟩ := AdelicGaloisAction.FiniteDimensionalMatrixCondition.xMemSubmodule hB hn
  have hspImpl := hk T (A 1 R) hCutEqMin
  have hSubmoduleEqSubmoduleIff : z ∈ submoduleInProof_2 (D.subDep z) := submoduleIff_9.2 fun _ h => h.2
  have hTm : T ≤ D.subDep z := by
    intro x hx
    by_contra hxn
    obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hxn inferInstance
    have e : ∀ y, y ⬝ᵥ (fun i => f fun j => if i = j then 1 else 0) = f y := fun y => (f.pi_apply_eq_sum_univ y).symm
    set r : MatrixMvPolynomialCondition D.n ℚ := fun i => f fun j => if i = j then 1 else 0 with hr
    have hr0 : ∀ u ∈ D.subDep z, u ⬝ᵥ r = 0 := fun u hu =>
      (e u).trans ((Submodule.mem_bot ℚ).1 (f2.le (Submodule.mem_map_of_mem hu)))
    have hW : submoduleInProof_2 (D.subDep z) ≤ LinearMap.ker (dotProductBilin ℝ ℝ (isAdicCompleteIdeal r)) := submoduleIff.2 fun u hu => by
      show isAdicCompleteIdeal r ⬝ᵥ isAdicCompleteIdeal u = 0
      have h1 : isAdicCompleteIdeal r ⬝ᵥ isAdicCompleteIdeal u = ((u ⬝ᵥ r : ℚ) : ℝ) := by
        simp only [isAdicCompleteIdeal, dotProduct]
        push_cast
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [h1, hr0 u hu, Rat.cast_zero]
    have hDistLeE : isAdicCompleteIdeal r ⬝ᵥ z = 0 := hW hSubmoduleEqSubmoduleIff
    set d : ℕ := ∏ j, (r j).den with hd
    have d0 : (d : ℚ) ≠ 0 := by
      exact Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j _ => (r j).den_nz)
    choose m hm using denEqM r
    have hxU : ((d : ℚ) • r) ∈ {x : Fin D.n → ℚ | ∀ l ∈ ({comapIdentity z} : Set (Fin D.n → ℂ)), l ⬝ᵥ (fun i => (x i : ℂ)) = 0} := by
      rintro l rfl
      have h2 : ((isAdicCompleteIdeal r ⬝ᵥ z : ℝ) : ℂ) = 0 := by rw [hDistLeE, Complex.ofReal_zero]
      have h3 : comapIdentity z ⬝ᵥ (fun i => (((d : ℚ) • r) i : ℂ)) = (d : ℂ) * ((isAdicCompleteIdeal r ⬝ᵥ z : ℝ) : ℂ) := by
        simp only [comapIdentity, isAdicCompleteIdeal, dotProduct, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        push_cast
        ring
      rw [h3, h2, mul_zero]
    have hden : ∀ i, (((d : ℚ) • r) i).den = 1 := fun i => by
      rw [Pi.smul_apply, smul_eq_mul, hm i]
      simp
    have hclImpl := hL _ hxU hden
    have h6Impl : ((d : ℚ) • r) ⬝ᵥ x = 0 := by
      refine AddSubgroup.closure_induction (p := fun y _ => y ⬝ᵥ x = 0) ?_ ?_ ?_ ?_ hclImpl
      · intro s hs
        obtain ⟨hsU, hs2Impl⟩ := hs
        have hsa : s = zeroLocusGt (fun i => (s i).num) := funext fun i => by
          simp only [zeroLocusGt]
          exact ((Rat.den_eq_one_iff _).1 (hs2Impl i).1).symm
        have h5 : ∑ i, (z i : ℂ) * ((s i : ℚ) : ℂ) = 0 := by simpa [comapIdentity, dotProduct] using hsU (comapIdentity z) rfl
        have ha : (fun i => (s i).num) ∈ TotalDegreeCondition := by
          refine ⟨fun i => ?_, ?_⟩
          · have h4 := (hs2Impl i).2
            rw [← (Rat.den_eq_one_iff _).1 (hs2Impl i).1] at h4
            exact_mod_cast h4
          · apply Complex.ofReal_injective
            push_cast
            rw [← h5]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hq : ((s i : ℚ) : ℂ) = ((s i).num : ℂ) := by
              rw [← Rat.cast_intCast (α := ℂ)]
              exact congrArg _ ((Rat.den_eq_one_iff _).1 (hs2Impl i).1).symm
            rw [hq]
            ring
        show s ⬝ᵥ x = 0
        rw [hsa]
        exact (hT x).1 hx _ ha
      · exact zero_dotProduct _
      · intro a b _ _ ha hb
        show (a + b) ⬝ᵥ x = 0
        rw [add_dotProduct, ha, hb, add_zero]
      · intro a _ ha
        show (-a) ⬝ᵥ x = 0
        rw [neg_dotProduct, ha, neg_zero]
    rw [smul_dotProduct, smul_eq_mul, dotProduct_comm, e x] at h6Impl
    exact f1 ((mul_eq_zero.1 h6Impl).resolve_left d0)
  have hsub : D.Sub T := fun x hx x' hx' => by
    have h7 : ad D.L ℚ x *ᵥ x' ∈ D.aevalEqPolynomial (D.subDep z) := Submodule.subset_span ⟨x, hTm hx, x', hTm hx', rfl⟩
    rw [hab, Submodule.mem_bot] at h7
    rw [h7]
    exact T.zero_mem
  have hzT : z ∈ submoduleInProof_2 T := toRMemSubmodule.2 fun φ => (hT _).2 fun a ha => by
    have h1 : ∑ i, ((a i : ℚ)) • z i = 0 := by
      rw [← ha.2]
      exact Finset.sum_congr rfl fun i _ => by rw [Rat.smul_def, Rat.cast_intCast]
    calc zeroLocusGt a ⬝ᵥ (φ ∘ z) = φ (∑ i, ((a i : ℚ)) • z i) := by
          simp only [zeroLocusGt, dotProduct, Function.comp_apply, map_sum, map_smul, smul_eq_mul]
      _ = 0 := by rw [h1, map_zero]
  have e : D.subDep z = T := le_antisymm (sInf_le ⟨hsub, hzT⟩) hTm
  rw [e]
  exact subgroupZMod_92 hspImpl (powBoundInProof_1169 hB hc)

end PureShimuraBounds.MatrixNatCastNatAbsTheory
