module
public import P.MetricUltralimits.UltraproductsAndIdempotents.FoundationsLemmas

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace SubringCondition_2
universe u

section Action
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ μ : Type}

theorem arithmeticActionEqSum [Fintype ι] (t : Matrix κ ι R) (x : ι → W) (k : κ) : arithmeticAction W t x k = ∑ i, t k i • x i := rfl

theorem arithmeticActionIdentity [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) :
    arithmeticAction W (s * t) x = arithmeticAction W s (arithmeticAction W t x) := ArithmeticProofFramework.arithmeticActionIdentity s t x

theorem arithmeticActionEqEval [Fintype ι] [DecidableEq ι] (x : ι → W) : arithmeticAction W (1 : Matrix ι ι R) x = x := ArithmeticProofFramework.arithmeticActionEqEval x

theorem arithmeticActionIdentity_5 [Fintype ι] (s t : Matrix κ ι R) (x : ι → W) : arithmeticAction W (s + t) x = arithmeticAction W s x + arithmeticAction W t x := ArithmeticProofFramework.arithmeticActionIdentity_5 s t x

theorem arithmeticActionEqZero [Fintype ι] (x : ι → W) : arithmeticAction W (0 : Matrix κ ι R) x = 0 := ArithmeticProofFramework.arithmeticActionEqZero x

end Action

def matrixInProof_287 {R ι : Type} (v : ι → R) : Matrix ι Unit R := fun i _ => v i

theorem matrixIdentity_540 {R ι κ : Type} [CommRing R] [Fintype ι] (t : Matrix κ ι R) (v : ι → R) :
    t * matrixInProof_287 v = matrixInProof_287 (t.mulVec v) := by ext i j; simp [matrixInProof_287, Matrix.mul_apply, Matrix.mulVec, dotProduct]

section Sub
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] in
theorem sIdentity_6 {A B : M.Sub ι} (h : ∀ x, x ∈ A.1 ↔ x ∈ B.1) : A = B := Subtype.ext (Submodule.ext h)
theorem addIff_3 {A B : M.Sub ι} {x : ι → M.W} : x ∈ (A ⊔ B).1 ↔ ∃ y ∈ A.1, ∃ z ∈ B.1, y + z = x := Submodule.mem_sup
theorem submoduleSystemIffArithmeticAction {t : Matrix κ ι R} {B : M.Sub κ} {x : ι → M.W} :
    x ∈ (B.comap t).1 ↔ arithmeticAction M.W t x ∈ B.1 := Iff.rfl
theorem aevalMemSubmodule_3 {U : M.Sub Unit} {x : ι → M.W} : x ∈ (U.pow ι).1 ↔ ∀ i, (fun _ => x i) ∈ U.1 := SubmoduleSystem.Sub.aevalMemSubmodule_3

theorem subEqTop_15 : (⊤ : M.Sub Unit).pow ι = ⊤ := SubmoduleSystem.Sub.subEqTop_3

theorem hIdentity (s : Matrix μ κ R) (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).map s = A.map (s * t) := SubmoduleSystem.Sub.hIdentity s t A

theorem matrixEqS [DecidableEq ι] (A : M.Sub ι) : A.map (1 : Matrix ι ι R) = A := SubmoduleSystem.Sub.matrixEqS A

theorem comapIffValuation_4 [DecidableEq ι] (A : M.Sub ι) : A.comap (1 : Matrix ι ι R) = A := SubmoduleSystem.Sub.comapIffValuation_4 A

theorem subEqTop_2 (t : Matrix κ ι R) : (⊤ : M.Sub κ).comap t = ⊤ := SubmoduleSystem.Sub.subEqTop_2 t

theorem arithmeticActionMembership_11 {U : M.Sub Unit} (t : Matrix κ ι R) {x : ι → M.W} (hx : x ∈ (U.pow ι).1) :
    arithmeticAction M.W t x ∈ (U.pow κ).1 := by
  rw [SubmoduleSystem.Sub.aevalMemSubmodule_3] at hx ⊢
  intro k
  have e : (fun _ : Unit => arithmeticAction M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by funext u; simp [ArithmeticProofFramework.arithmeticActionEqSum, Finset.sum_apply]
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hx i)

theorem iffArithmeticCondition {U : M.Sub Unit} {x : Unit → M.W} : x ∈ (U.pow Unit).1 ↔ x ∈ U.1 := by rw [SubmoduleSystem.Sub.aevalMemSubmodule_3]; exact ⟨fun hx => hx (), fun hx _ => hx⟩

theorem arithmeticActionMembership_9 {U : M.Sub Unit} (v : ι → R) {x : Unit → M.W} (hx : x ∈ U.1) :
    arithmeticAction M.W (matrixInProof_287 v) x ∈ (U.pow ι).1 := arithmeticActionMembership_11 (matrixInProof_287 v) (iffArithmeticCondition.2 hx)

end Sub

structure ArithmeticCondition {R ι κ : Type} [CommRing R] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (s : Matrix κ ι R) (r : Matrix ι κ R) (c : ι → R) (d : Matrix Unit ι R) : Prop where
  bijectiveKer : s * r = 1
  hValueEqZero_4 : s * matrixInProof_287 c = 0
  fueterPolyaConjectureStatement : r * s + matrixInProof_287 c * d = 1

namespace ArithmeticCondition
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {s : Matrix κ ι R} {r : Matrix ι κ R} {c : ι → R} {d : Matrix Unit ι R}

theorem ofRealIdentity_3 {R' : Type} [CommRing R'] (f : R →+* R') (h : ArithmeticCondition s r c d) :
    ArithmeticCondition (s.map f) (r.map f) (fun i => f (c i)) (d.map f) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Matrix.map_mul, h.bijectiveKer, Matrix.map_one _ f.map_zero f.map_one]
  · change s.map f * (matrixInProof_287 c).map f = 0
    rw [← Matrix.map_mul, h.hValueEqZero_4, Matrix.map_zero _ f.map_zero]
  · change r.map f * s.map f + (matrixInProof_287 c).map f * d.map f = 1
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ f.map_add, h.fueterPolyaConjectureStatement,
      Matrix.map_one _ f.map_zero f.map_one]

theorem arithmeticActionEqY_4 (h : ArithmeticCondition s r c d) (y : κ → M.W) : arithmeticAction M.W s (arithmeticAction M.W r y) = y := by rw [← ArithmeticProofFramework.arithmeticActionIdentity, h.bijectiveKer, ArithmeticProofFramework.arithmeticActionEqEval]

theorem arithmeticActionEqZero_3 (h : ArithmeticCondition s r c d) (z : Unit → M.W) : arithmeticAction M.W s (arithmeticAction M.W (matrixInProof_287 c) z) = 0 := by rw [← ArithmeticProofFramework.arithmeticActionIdentity, h.hValueEqZero_4, ArithmeticProofFramework.arithmeticActionEqZero]

theorem arithmeticActionEqX_4 (h : ArithmeticCondition s r c d) {x : ι → M.W} (hx : arithmeticAction M.W s x = 0) :
    arithmeticAction M.W (matrixInProof_287 c) (arithmeticAction M.W d x) = x := by
  have e := congrArg (fun t : Matrix ι ι R => arithmeticAction M.W t x) h.fueterPolyaConjectureStatement
  simpa only [ArithmeticProofFramework.arithmeticActionIdentity_5, ArithmeticProofFramework.arithmeticActionIdentity, ArithmeticProofFramework.arithmeticActionEqEval, hx, map_zero, zero_add] using e

variable (U : M.Sub Unit)

theorem comapSubmoduleEqSub (h : ArithmeticCondition s r c d) {Y : M.Sub κ} (hY : Y ≤ U.pow κ) : (U.pow ι ⊓ Y.comap s).map s = Y := by
  rw [SubmoduleSystem.Sub.comapSubmoduleIdentity_2]
  exact inf_eq_right.2 fun y hy => ⟨arithmeticAction M.W r y, arithmeticActionMembership_11 r (hY hy), h.arithmeticActionEqY_4 y⟩

theorem scalarColumnImageEqComapSubmodule (h : ArithmeticCondition s r c d) (B : M.Sub κ) (u : κ → R) :
    U.pow ι ⊓ (B ⊔ U.columnImage u).comap s = (U.pow ι ⊓ B.comap s) ⊔ U.columnImage (r.mulVec u) := by
  have hvImpl : ∀ (v : ι → R) (w : M.W), (fun i => v i • w) = arithmeticAction M.W (matrixInProof_287 v) (fun _ : Unit => w) := by intro v w; funext i; simp [ArithmeticProofFramework.arithmeticActionEqSum, matrixInProof_287]
  have hs : ∀ w : M.W, arithmeticAction M.W s (fun i => r.mulVec u i • w) = fun k => u k • w := by
    intro w
    have hu : (fun k => u k • w) = arithmeticAction M.W (matrixInProof_287 u) (fun _ : Unit => w) := by funext k; simp [ArithmeticProofFramework.arithmeticActionEqSum, matrixInProof_287]
    rw [hvImpl (r.mulVec u) w, hu, ← ArithmeticProofFramework.arithmeticActionIdentity, matrixIdentity_540, Matrix.mulVec_mulVec, h.bijectiveKer, Matrix.one_mulVec]
  apply le_antisymm
  · intro x hx
    have hx' : x ∈ (U.pow ι).1 ⊓ ((B ⊔ U.columnImage u).comap s).1 := hx
    obtain ⟨hxU, hxs⟩ := Submodule.mem_inf.1 hx'
    obtain ⟨b, hb, z, hz, hbz⟩ := Submodule.mem_sup.1 (SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction.1 hxs)
    obtain ⟨w, hw, rfl⟩ := SubmoduleSystem.Sub.scalarColumnImageIff.1 hz
    have hcol : (fun i => r.mulVec u i • w) ∈ (U.pow ι).1 := by
      rw [hvImpl]
      exact arithmeticActionMembership_9 _ hw
    refine Submodule.mem_sup.2 ⟨x - fun i => r.mulVec u i • w, ?_, _, SubmoduleSystem.Sub.scalarColumnImageIff.2 ⟨w, hw, rfl⟩, sub_add_cancel _ _⟩
    refine Submodule.mem_inf.2 ⟨sub_mem hxU hcol, ?_⟩
    show arithmeticAction M.W s (x - fun i => r.mulVec u i • w) ∈ B.1
    rw [map_sub, hs, ← hbz, add_sub_cancel_right]
    exact hb
  · refine sup_le (inf_le_inf_left _ (SubmoduleSystem.Sub.monotoneSetoid s le_sup_left)) ?_
    intro x hx
    obtain ⟨w, hw, rfl⟩ := SubmoduleSystem.Sub.scalarColumnImageIff.1 hx
    refine Submodule.mem_inf.2 ⟨?_, ?_⟩
    · rw [hvImpl]
      exact arithmeticActionMembership_9 _ hw
    · show arithmeticAction M.W s (fun i => r.mulVec u i • w) ∈ (B ⊔ U.columnImage u).1
      rw [hs]
      exact Submodule.mem_sup_right (SubmoduleSystem.Sub.scalarColumnImageIff.2 ⟨w, hw, rfl⟩)

theorem algebraMapEqI (h : ArithmeticCondition s r c d) {Z : M.Sub ι} (hZImpl : Z ≤ U.pow ι) :
    U.pow ι ⊓ (Z.map s).comap s = Z ⊔ U.columnImage c := by
  apply le_antisymm
  · intro x hx
    have hx' : x ∈ (U.pow ι).1 ⊓ ((Z.map s).comap s).1 := hx
    obtain ⟨hxU, hxs⟩ := Submodule.mem_inf.1 hx'
    obtain ⟨z, hz, hzx⟩ := SubmoduleSystem.Sub.specIffTop.1 (SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction.1 hxs)
    have hzUImpl : z ∈ (U.pow ι).1 := hZImpl hz
    have hk : arithmeticAction M.W s (x - z) = 0 := by rw [map_sub, hzx, sub_self]
    have hd : arithmeticAction M.W d (x - z) ∈ U.1 := iffArithmeticCondition.1 (arithmeticActionMembership_11 d (sub_mem hxU hzUImpl))
    have hcol : x - z ∈ (U.columnImage c).1 := ⟨_, hd, h.arithmeticActionEqX_4 hk⟩
    exact Submodule.mem_sup.2 ⟨z, hz, x - z, hcol, add_sub_cancel _ _⟩
  · refine sup_le (le_inf hZImpl (SubmoduleSystem.Sub.comapSubmoduleIff.1 le_rfl)) ?_
    intro x hx
    obtain ⟨w, hw, rfl⟩ := SubmoduleSystem.Sub.specIffTop.1 hx
    refine Submodule.mem_inf.2 ⟨arithmeticActionMembership_9 c hw, ?_⟩
    show arithmeticAction M.W s (arithmeticAction M.W (matrixInProof_287 c) w) ∈ (Z.map s).1
    rw [h.arithmeticActionEqZero_3]
    exact zero_mem _

end ArithmeticCondition

section Rel
variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {s : Matrix κ ι R} {r : Matrix ι κ R} {c : ι → R} {d : Matrix Unit ι R}

theorem relEqENNReal_16 (M : MeasuredSubmoduleSystem.{u} R) (A B : M.toSubmoduleSystem.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical
  have e := M.rel_map (1 : Matrix ι ι R) A B
  rwa [SubmoduleSystem.Sub.matrixEqS, SubmoduleSystem.Sub.comapIffValuation_4] at e

theorem ArithmeticCondition.relIdentity_54 (h : ArithmeticCondition s r c d) (M : MeasuredSubmoduleSystem.{u} R) (U : M.toSubmoduleSystem.Sub Unit) {Y : M.toSubmoduleSystem.Sub κ}
    (hY : Y ≤ U.pow κ) (B : M.toSubmoduleSystem.Sub κ) :
    M.rel (U.pow ι ⊓ Y.comap s) (U.pow ι ⊓ B.comap s) = M.rel Y B := by
  have hP : U.pow ι ⊓ Y.comap s ≤ U.pow ι := inf_le_left
  calc M.rel (U.pow ι ⊓ Y.comap s) (U.pow ι ⊓ B.comap s)
      = M.rel (U.pow ι ⊓ Y.comap s) ((U.pow ι ⊓ Y.comap s) ⊓ (U.pow ι ⊓ B.comap s)) :=
        (M.rel_inf _ _).symm
    _ = M.rel (U.pow ι ⊓ Y.comap s) ((U.pow ι ⊓ Y.comap s) ⊓ B.comap s) := by
        rw [← inf_assoc, inf_eq_left.2 hP]
    _ = M.rel (U.pow ι ⊓ Y.comap s) (B.comap s) := M.rel_inf _ _
    _ = M.rel ((U.pow ι ⊓ Y.comap s).map s ⊔ B) B := (M.rel_map s _ _).symm
    _ = M.rel Y B := by rw [h.comapSubmoduleEqSub U hY, relEqENNReal_16]

theorem ArithmeticCondition.comapSubmoduleEqSub_2 (h : ArithmeticCondition s r c d) (M : FiniteMassSubmoduleSystem.{u} R) (hc : Fintype.card ι = Fintype.card κ + 1)
    (T : M.Sub κ) : FiniteMassSubmoduleSystem.rank (M := M) (T.comap s) = FiniteMassSubmoduleSystem.rank T + M.mass := by
  have hsurj : (⊤ : M.Sub ι).map s = ⊤ := by
    have e := h.comapSubmoduleEqSub (⊤ : M.Sub Unit) (Y := ⊤) (by simp)
    rwa [subEqTop_15, subEqTop_2, inf_top_eq] at e
  have hkerImpl : FiniteMassSubmoduleSystem.rank (M := M) ((⊥ : M.Sub κ).comap s) = M.mass := by
    have e := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (M := M) s (⊤ : M.Sub ι)
    rw [hsurj, top_inf_eq, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, hc] at e
    push_cast at e
    linear_combination -e
  have e := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (M := M) s (T.comap s)
  rw [SubmoduleSystem.Sub.comapSubmoduleEqSub, hsurj, top_inf_eq, inf_eq_right.2 (SubmoduleSystem.Sub.monotoneSetoid s bot_le), hkerImpl] at e
  exact e

end Rel

end SubringCondition_2
end ArithmeticProofFramework
