A Lean proof attempt in LANA IUT arithmetic geometry failed. Here is a normalized excerpt of the available facts. No other comments or proof ideas are included.
D : Iut.InitialThetaData, F = D.F, d=[F:ℚ], E = D.E, J = E.j, S = D.qPilot.badFinset, L = D.ℓ ≥ 5 prime, s = mean of 1²,..,((L−1)/2)².
Each w∈S is multiplicative, |J|_w>1, A_w=−ord_w J > 0, 6 divides A_w and L is coprime to A_w. If w and u lie above the same place of Fmod their A values agree.
X = (Σ_{w∈S} f_w A_w log p_w)/d = D.qPilot.logQ
For every n∈ℕ, J−n≠0 and
X = (Σ_{w∉S finite} −log |J−n|_w + Σ_{v infinite} −mult(v) log |J−n|_v)/d
V=logVol D (hullOf D (vcI D)), G=gap D
B=Joint.jointBudget D ≤ V, 0 < EE.guaranteed D ≤ Joint.residueMean D ≤ G.
⊢ X ≤ (2L/(s−1)) (V+G)
Known countercheck: synthetic local records satisfying a subset of these conditions could increase X while preserving all fractional parts; none of the old tables passes 6-divisibility. They are not examples of D. No actual D is supplied.
