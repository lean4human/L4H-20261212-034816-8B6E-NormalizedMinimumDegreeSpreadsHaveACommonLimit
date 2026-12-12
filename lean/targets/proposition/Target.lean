import Mathlib

open Filter
open scoped Classical Topology

noncomputable def caroZarb35BackNeighbors {n : ℕ} (G : SimpleGraph (Fin n))
    (order : Fin n ≃ Fin n) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun v => G.Adj (order i) v ∧ order.symm v < i

abbrev caroZarb35SaturatedOrder {n : ℕ} (G : SimpleGraph (Fin n))
    (d : ℕ) (order : Fin n ≃ Fin n) : Prop :=
  ∀ i : Fin n, (caroZarb35BackNeighbors G order i).card = min d i.val

abbrev caroZarb35IsDTree {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) : Prop :=
  d ≤ n ∧ ∃ order : Fin n ≃ Fin n, caroZarb35SaturatedOrder G d order ∧
    ∀ i : Fin n, d ≤ i.val →
      G.IsClique (caroZarb35BackNeighbors G order i : Set (Fin n))

noncomputable def caroZarb35DegreeSpread {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℕ :=
  (Finset.range (Fintype.card (Fin n) + 1)).sup fun a =>
    (Finset.univ.filter fun v => a ≤ G.degree v ∧ G.degree v ≤ a + k).card

/-- The saturated-order characterization of edge-maximal degeneracy is Lemma 5 in the paper. -/
noncomputable def caroZarb35MD (n d k : ℕ) : ℕ :=
  sInf {s | ∃ G : SimpleGraph (Fin n),
    (∃ order : Fin n ≃ Fin n, caroZarb35SaturatedOrder G d order) ∧
      caroZarb35DegreeSpread G k = s}

noncomputable def caroZarb35MT (n d k : ℕ) : ℕ :=
  sInf {s | ∃ G : SimpleGraph (Fin n), caroZarb35IsDTree G d ∧ caroZarb35DegreeSpread G k = s}

/-- With fixed d, the paper's orders n ≥ d + 1 form a cofinal tail of ℕ. -/
def wishpool_target_prop : Prop :=
  ∀ d k : ℕ, 0 < d → ∃ c : ℝ,
    Tendsto (fun n : ℕ => (caroZarb35MT n d k : ℝ) / (n : ℝ)) atTop (𝓝 c) ∧
    Tendsto (fun n : ℕ => (caroZarb35MD n d k : ℝ) / (n : ℝ)) atTop (𝓝 c)
