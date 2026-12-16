module
public import P.EffectiveFaltingsCosets.EffectiveCosetList.GPointConditionCondition
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.NNeAddSubgroup
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.FIdentity
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.EvalIdentity
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.SubmoduleDerivation
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.CoeffConditionMemSubmodule

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GCondition_2
open MvPolynomial Arithmetic.V.EffectiveForm

namespace AddSubmonoidEuclideanSpaceCondition

variable (S : UltrafilterTendstoTendstoCharZero)

def specialiseImpl (θ : S.k) (a : MvPolynomial (Option (Fin (S.r + 1))) ℤ) : MvPolynomial (Fin (S.r + 1)) S.E :=
  aeval (fun i : Option (Fin (S.r + 1)) => i.elim (C (algebraMap S.k S.E θ)) X) a

theorem aevalIdentity_37 (θ : S.k) {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (z : Fin (S.r + 1) → L) (a : MvPolynomial (Option (Fin (S.r + 1))) ℤ) :
    aeval z (specialiseImpl S θ a) = aeval (fun i => i.elim (algebraMap S.k L θ) z) a := by
  rw [specialiseImpl, ← AlgHom.restrictScalars_apply ℤ (aeval z), comp_aeval_apply]
  refine congrArg (fun w => aeval w a) (funext fun i => ?_)
  cases i with
  | none => simp [IsScalarTower.algebraMap_apply S.k S.E L]
  | some l => simp

theorem derivationGtHomogeneous {K₀ Ω : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (ι : K₀ →ₐ[S.E] Ω) (P₀ : S.G.Point K₀)
    {D : Derivation S.E K₀ K₀} (hD : DerivationIntegralIdentityCondition (fun U : Derivation S.E K₀ K₀ => S.homogeneousRestrictScalars U P₀) D)
    {D' : Derivation S.E Ω Ω} (hD' : ∀ c, D' (ι c) = ι (D c)) :
    DerivationIntegralIdentityCondition (fun V : Derivation S.E Ω Ω => S.homogeneousRestrictScalars V (S.G.map S.homogeneous (ι.restrictScalars S.k) P₀)) D' := by
  set W := Submodule.span Ω (Set.range fun (U : Derivation S.E K₀ K₀) (_ : Unit) a => ι (S.homogeneousRestrictScalars U P₀ a))
  have key : ∀ v ∈ W, (fun i a => D' (v i a)) ∈ W := by
    intro v hvImpl
    induction hvImpl using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨U, rfl⟩ := hx
      obtain ⟨U', hU'⟩ := hD U
      refine Submodule.subset_span ⟨U', funext fun _ => funext fun a => ?_⟩
      rw [hD']
      exact congrArg ι (congrFun hU' a).symm
    | zero =>
      convert W.zero_mem using 1
      funext i a
      simp
    | add x y _ _ hx hy =>
      convert W.add_mem hx hy using 1
      funext i a
      simp
    | smul c x hxW hx =>
      convert W.add_mem (W.smul_mem c hx) (W.smul_mem (D' c) hxW) using 1
      funext i a
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Derivation.leibniz]
      ring
  intro V
  have hV : (fun _ : Unit => S.homogeneousRestrictScalars V (S.G.map S.homogeneous (ι.restrictScalars S.k) P₀)) ∈ W :=
    (S.derivationIffSubmodule ι (fun _ : Unit => P₀) _).1 ⟨V, fun _ => rfl⟩
  obtain ⟨V', hV'⟩ := (S.derivationIffSubmodule ι (fun _ : Unit => P₀) _).2 (key _ hV)
  exact ⟨V', funext fun a => (congrFun (hV' ()) a).symm⟩

end AddSubmonoidEuclideanSpaceCondition

theorem aevalIdentity_214 (S : UltrafilterTendstoTendstoCharZero) {g : ℕ} {θ : S.k} {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.Point Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω} (C : IntermediateField S.E Ω) (Γ : S.CharZeroPointLamGData g θ P o ξ C)
    {H : AddSubgroup (S.G.Point S.E)} (hH : H ≤ S.addSubgroupPoint P) (hdivImpl : NumberFieldCondition H)
    {a b : MvPolynomial (Option (Fin (S.r + 1))) ℤ} {f : Ω} (hf : f ∈ C)
    (hab : f * aeval (fun i => i.elim (algebraMap S.k Ω θ) ξ) b = aeval (fun i => i.elim (algebraMap S.k Ω θ) ξ) a)
    {p : S.G.Point S.E} {x y : Fin (S.r + 1) → S.E} (hp : p.SrcCompatAevalIffTgtData x) (hx : MvPolynomialAevalCondition_3 S.E ξ x)
    {s : S.G.Point S.E} (hs : s ∈ H) (hy : (p + s).SrcCompatAevalIffTgtData y) (hyo : y o = 1)
    (hbx : aeval (fun i => i.elim (algebraMap S.k S.E θ) x) b ≠ 0)
    (hby : aeval (fun i => i.elim (algebraMap S.k S.E θ) y) b ≠ 0) :
    aeval (fun i => i.elim (algebraMap S.k S.E θ) x) a / aeval (fun i => i.elim (algebraMap S.k S.E θ) x) b =
      aeval (fun i => i.elim (algebraMap S.k S.E θ) y) a / aeval (fun i => i.elim (algebraMap S.k S.E θ) y) b := by
  classical
  obtain ⟨K₀, P₀, hgen, hP₀⟩ := S.generatesEqP P
  have hgen' := hgen
  obtain ⟨o', finiteIndexInProof, hch', hSmulIdentity_4, -⟩ := hgen'
  have hMem_49 : P.SrcCompatAevalIffTgtData fun l => K₀.val (finiteIndexInProof l) := by
    rw [← hP₀]
    exact S.G.pointGtHIdentityGt S.homogeneous (K₀.val.restrictScalars S.k) hSmulIdentity_4
  obtain ⟨u, -, inrInProof_41⟩ := hMem_49.existsAlgebraMapRange Γ.hasImpl
  have hu1 : 1 = u * K₀.val (finiteIndexInProof o) := by
    have h := congrFun inrInProof_41 o
    rwa [Γ.mvPolynomialInProof_35.2.1] at h
  have hFiniteIndexIdentity : finiteIndexInProof o ≠ 0 := fun h0 => by simp [h0] at hu1
  set mvPolynomialInProof_1018 : Fin (S.r + 1) → K₀ := fun l => finiteIndexInProof l / finiteIndexInProof o with finiteIndexInProof_81
  have stepCondition_30 : (fun l => K₀.val (mvPolynomialInProof_1018 l)) = ξ := by
    funext l
    have h1 : ξ l = u * K₀.val (finiteIndexInProof l) := congrFun inrInProof_41 l
    have hNeInProof : K₀.val (finiteIndexInProof o) ≠ 0 := (map_ne_zero _).2 hFiniteIndexIdentity
    rw [finiteIndexInProof_81, map_div₀, div_eq_iff hNeInProof, h1]
    linear_combination K₀.val (finiteIndexInProof l) * hu1
  have hByIdentity_427 : P₀.SrcCompatAevalIffTgtData mvPolynomialInProof_1018 := by
    convert hSmulIdentity_4.smul (inv_ne_zero hFiniteIndexIdentity) using 1
    funext l
    simp [finiteIndexInProof_81, div_eq_inv_mul]
  have hDivSelfIdentity_2 : mvPolynomialInProof_1018 o = 1 := div_self hFiniteIndexIdentity
  have hcoe : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, K₀.val (aeval mvPolynomialInProof_1018 q) = aeval ξ q := fun q => by
    rw [comp_aeval_apply, stepCondition_30]
  set a' := AddSubmonoidEuclideanSpaceCondition.specialiseImpl S θ a
  set b' := AddSubmonoidEuclideanSpaceCondition.specialiseImpl S θ b
  have hKaehlerDifferentialIdentity_4 : aeval ξ b' ≠ 0 := fun h => hbx (by rw [← AddSubmonoidEuclideanSpaceCondition.aevalIdentity_37]; exact hx _ h)
  have hfab : f = aeval ξ a' / aeval ξ b' := by
    rw [eq_div_iff hKaehlerDifferentialIdentity_4, AddSubmonoidEuclideanSpaceCondition.aevalIdentity_37, AddSubmonoidEuclideanSpaceCondition.aevalIdentity_37]
    exact hab
  set f₀ : K₀ := aeval mvPolynomialInProof_1018 a' / aeval mvPolynomialInProof_1018 b' with aevalInProof_106
  have hf₀ : K₀.val f₀ = f := by rw [aevalInProof_106, map_div₀, hcoe, hcoe, hfab]
  obtain ⟨CK, hN, hCK⟩ :=
    CorollariesLogCotangentCondition_3.finiteDimensionalLeFinrank (k := S.k) (ω := S.ω) (E := S.E) (K := K₀) S.closed hch'
  have hElimGtIdentity : ∀ U : Derivation S.E K₀ K₀, S.homogeneousRestrictScalars U P₀ = CorollariesLogCotangentCondition_3.derivationInProof_13 (E := S.E) S.ω o' finiteIndexInProof U :=
    fun U => funext fun a => S.G.evalIdentity_11 S.homogeneous a _ hSmulIdentity_4 hch'
  have hkill : ∀ D : Derivation S.E K₀ K₀,
      DerivationIntegralIdentityCondition (CorollariesLogCotangentCondition_3.derivationInProof_13 (E := S.E) S.ω o' finiteIndexInProof) D → D f₀ = 0 := by
    intro D hD
    have hDv : DerivationIntegralIdentityCondition (fun U : Derivation S.E K₀ K₀ => S.homogeneousRestrictScalars U P₀) D := by
      intro U
      obtain ⟨U', hU'⟩ := hD U
      exact ⟨U', by simpa only [hElimGtIdentity] using hU'⟩
    obtain ⟨D', hD'⟩ := FiniteOfAlgebraicIndependentOreTheory.algebraMapIdentity_16 (E := S.E) (C := K₀) (K := Ω) D
    have hst := AddSubmonoidEuclideanSpaceCondition.derivationGtHomogeneous S K₀.val P₀ hDv (D' := D') fun c => hD' c
    rw [hP₀] at hst
    have hu : ∀ i, D' (algebraMap C Ω (Γ.u i)) = 0 := (Γ.stationary D').1 hst
    have hC0Impl : D' f = 0 :=
      FiniteOfAlgebraicIndependentOreTheory.valueEqZero_34 (D'.restrictScalars ℚ)
        (by rintro _ ⟨j, rfl⟩; exact hu j) ((Γ.closure f).1 ⟨⟨f, hf⟩, rfl⟩)
    have h1 := hD' f₀
    rw [show algebraMap K₀ Ω f₀ = K₀.val f₀ from rfl, hf₀, hC0Impl] at h1
    exact (algebraMap K₀ Ω).injective (h1.symm.trans (map_zero _).symm)
  have hHkillIdentity_2 : f₀ ∈ CK := hCK f₀ hkill
  have hstab : S.addSubgroupPoint P = S.addSubgroupPoint P₀ := by
    rw [← hP₀, UltrafilterTendstoTendstoCharZero.addSubgroupPoint, UltrafilterTendstoTendstoCharZero.addSubgroupPoint, S.supportMatrixIdentity]
  have hHs : H ≤ S.addSubgroupPoint P₀ := hstab ▸ hH
  obtain ⟨T, hT⟩ := UltrafilterTendstoTendstoCharZero.GeneratesInProof.homogeneousEqConst S hgen
  set τ : K₀ →ₐ[S.E] K₀ := (T (.ofAdd ⟨s, hHs hs⟩) : K₀ →ₐ[S.E] K₀)
  have hτ : S.G.map S.homogeneous (τ.restrictScalars S.k) P₀ = P₀ + S.const K₀ s := hT ⟨s, hHs hs⟩
  have hCardIdentity_10 : τ f₀ = f₀ :=
    CorollariesLogCotangentCondition_14.fIdentity_22 S hgen hHs hdivImpl hch' hSmulIdentity_4 CK hN hs τ hτ f₀ hHkillIdentity_2
  have hrel : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval mvPolynomialInProof_1018 q = 0 → eval x q = 0 := fun q hq => by
    rw [← aeval_eq_eval]
    exact hx q (by rw [← hcoe, hq, map_zero])
  have hEvalNeAevalEqEval : eval x b' ≠ 0 := by rwa [← aeval_eq_eval, AddSubmonoidEuclideanSpaceCondition.aevalIdentity_37]
  have hMemUnionIdentity : eval y b' ≠ 0 := by rwa [← aeval_eq_eval, AddSubmonoidEuclideanSpaceCondition.aevalIdentity_37]
  have key := CorollariesLogCotangentCondition_14.evalIdentity_138 S hByIdentity_427 hDivSelfIdentity_2 τ hτ hCardIdentity_10 hp hrel hy hyo hEvalNeAevalEqEval hMemUnionIdentity
  simp only [← aeval_eq_eval, a', b', AddSubmonoidEuclideanSpaceCondition.aevalIdentity_37] at key
  exact key

end Corollaries.LogCotangent.GCondition_2
