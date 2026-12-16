import P.AbcPolynomialMethod.AllDegreesAbcConstants.ArithmeticAllDegreesFormCondition
import P.AbcPolynomialMethod.AllDegreesAbc.ToFunSupportMonomial
import P.AbcPolynomialMethod.AllDegreesAbc.InductionLinearWeight
import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticCondition
import P.AbcPolynomialMethod.AllDegreesAbc.TransLeCeilLe

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open Arithmetic.E.ConstantHAbcStatementCondition (ArithmeticCarrier ArithmeticCarrier_3 aevalIff_5 inrInProof zilberPinkHeightsIdentity supportSup hom mvPolynomialInProof_53 subfieldInProof_16 subfieldInProof_33 subfieldInProof_30 inrAevalIff)

namespace PrimeMvPolynomialCondition_21

def elimInr_11 {κ' κ : Type} (n : ℕ) (e : κ' → κ) (v : elimInr fun _ : κ' => n) : elimInr fun _ : κ => n :=
  ⟨(e v.1.1, v.1.2), v.2⟩

theorem injectiveElimInr_2 {κ' κ : Type} (n : ℕ) {e : κ' → κ} (he : Function.Injective e) :
    Function.Injective (elimInr_11 n e) := by
  intro v w h
  have h' := congrArg Subtype.val h
  simp only [elimInr_11, Prod.mk.injEq] at h'
  exact Subtype.ext (Prod.ext (he h'.1) h'.2)

theorem finsuppIdentity_5 {κ' κ : Type} (p n : ℕ) (e : κ' → κ) (a : ProjectiveVarietiesCondition fun _ : κ' => n) :
    asIdealEqP p 1 (Finsupp.mapDomain (elimInr_11 n e) a) = asIdealEqP p 1 a := by
  unfold asIdealEqP
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb]
  | single v m => rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single]; rfl

theorem renameMembership_2 {κ' κ : Type} (p : ℕ) (K : Type) [Field K] (n k : ℕ) {e : κ' → κ}
    (he : Function.Injective e) {F : idealMvPowerSeries K fun _ : κ' => n}
    (hF : F ∈ submoduleDep_3 p (fun _ : κ' => n) K 1 1 ⊓ submoduleDep p (fun _ : κ' => n) K 1 k) :
    rename (elimInr_11 n e) F ∈ submoduleDep_3 p (fun _ : κ => n) K 1 1 ⊓ submoduleDep p (fun _ : κ => n) K 1 k := by
  classical
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hF
  rw [submoduleDep_3, mem_restrictSupport_iff] at h1
  rw [submoduleDep, mem_restrictSupport_iff] at h2
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · rw [submoduleDep_3, mem_restrictSupport_iff, support_rename_of_injective (injectiveElimInr_2 n he),
        Finset.coe_image]
    rintro _ ⟨b, hb, rfl⟩
    show 1 ≤ asIdealEqP p 1 _
    rw [finsuppIdentity_5]
    exact h1 hb
  · rw [submoduleDep, mem_restrictSupport_iff, support_rename_of_injective (injectiveElimInr_2 n he),
        Finset.coe_image]
    rintro _ ⟨b, hb, rfl⟩
    show asIdealEqP p 1 _ ≤ k
    rw [finsuppIdentity_5]
    exact h2 hb

theorem renameElimInrLe {κ' κ : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (n k : ℕ)
    (r : Pt p κ (idealMvPowerSeries K fun _ : ι => n)) {e : κ' → κ} (he : Function.Injective e) :
    submoduleInProof_15 p K n k (r ∘ e) ≤ submoduleInProof_15 p K n k r := by
  rintro _ ⟨F, hF, rfl⟩
  refine ⟨rename (elimInr_11 n e) F, renameMembership_2 p K n k he hF, ?_⟩
  simp only [AlgHom.toLinearMap_apply, ev, aeval_rename]
  rfl

theorem mvPolynomialInl_4 {ι : Type} {s : ℕ} (w : ι → ℕ) (l : ι) :
    hom (φ := Unit) (s := s) w (supportSup w (X l)) (X l : MvPolynomial ι ℤ) = X (Sum.inl l) := by
  classical
  simp only [hom, supportSup, support_X, Finset.sum_singleton, Finset.sup_singleton, coeff_X,
      Finsupp.weight_single,
    one_smul, tsub_self, Finsupp.single_zero, add_zero, Finsupp.mapDomain_single]
  rfl

theorem subfieldInProof_97 {ι κ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (n k : ℕ) (τ : ι → ℝ) (u : ℕ → ι)
    (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (E : κ → ℕ) (x : ArithmeticCarrier_3 Empty Unit s) :
    subfieldInProof_16 (s := s) p n k τ (fun i => i.elim) (mvPolynomialInProof_138 u) x =
      evalWittVector_2 p n (relativeLogHeightImpl n k τ E ρ u) (Sum.map Empty.elim id x) := by
  rcases x with i | ⟨⟨j, f⟩, a⟩
  · exact i.elim
  · fin_cases a <;> simp [subfieldInProof_16, evalWittVector_2, relativeLogHeightImpl, mvPolynomialInProof_53, mvPolynomialInProof_138, mvPolynomialInl_4]

theorem subfieldIdentity_31 {ι : Type} (p : ℕ) [Fact p.Prime] (n : ℕ) (u : ℕ → ι) (g : ℕ → ℕ) (j : ℕ) :
    subfieldInProof_33 p n (mvPolynomialInProof_138 u) (fun j _ => g j) j () = subfieldInProof_41 p n u g j () := by
  simp [subfieldInProof_33, subfieldInProof_41, mvPolynomialInProof_138]

theorem subfieldInProof_91 {ι : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (n : ℕ) (g : ℕ → ℕ) (j : ℕ) :
    subfieldInProof_30 (ι := ι) (s := s) p n (fun j _ => g j) j () =
        subfieldInProof_41 p n (arithmeticAllDegreesForm_6 (ι := ι) s) g j () := by
  simp [subfieldInProof_30, subfieldInProof_41, arithmeticAllDegreesForm_6]

end PrimeMvPolynomialCondition_21

open PrimeMvPolynomialCondition_21 in
theorem leTransArithmetic : PrimeMvPolynomialCondition_21 := by
  intro ι κ _ _ n s k hn hnk τ u g p _ ρ E hτ j hj hg A hA
  have hk : 1 ≤ k := le_trans hn hnk
  obtain ⟨h1, h2⟩ := Arithmetic.E.ConstantHAbcStatementCondition.transLeCeilLe Arithmetic.E.ConstantHAbcStatementCondition.exa Arithmetic.E.ConstantHAbcStatementCondition.castPosOut
    Arithmetic.E.ConstantHAbcStatementCondition.haveICharP_2 ι Empty Unit n s k hn hnk τ (fun i => i.elim) (mvPolynomialInProof_138 u)
        (fun j _ => g j) p hτ j hj ()
    (by simpa [mvPolynomialInProof_138] using hk) hg A hA
  rw [subfieldIdentity_31] at h1 h2
  rw [subfieldInProof_91] at h2
  refine ⟨h1, ?_⟩
  have hr : subfieldInProof_16 (s := s) p n k τ (fun i => i.elim) (mvPolynomialInProof_138 u) =
      evalWittVector_2 p n (relativeLogHeightImpl n k τ E ρ u) ∘ Sum.map Empty.elim id := funext (subfieldInProof_97 p n k τ u ρ E)
  have hinj : Function.Injective (Sum.map (Empty.elim : Empty → κ)
      (id : (Fin s × Unit) × Fin 2 → _)) :=
    Sum.map_injective.2 ⟨fun a => a.elim, Function.injective_id⟩
  rw [hr] at h2
  have hle := renameElimInrLe p (ResidueGeometry.PrimeFieldClosure p) n (Arithmetic.E.ConstantHAbcStatementCondition.traceEqMul k)
      (evalWittVector_2 p n (relativeLogHeightImpl n k τ E ρ u)) hinj
  exact (mul_le_mul' (sup_le_sup_left hle _) le_rfl) h2
