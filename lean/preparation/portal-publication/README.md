# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Markov realization of the BDI plus minus symmetry class

## Original statement

    Does there exist a finite-state continuous-time Markov generator in the symmetry class $\mathrm{BDI}^{+-}$? Construct a generator satisfying the conditions below, or prove that none exists for any positive finite number of states.

## Source or original work

    Lucas Sá, Pedro Ribeiro, Tomaž Prosen and Denis Bernard, Symmetry classes of classical stochastic processes, Journal of Statistical Physics, volume 192, article 41, 2025. Second arXiv version dated 12 March 2025. Section Six, first paragraph on printed page twenty-two. Section Two gives the defining equations and the class is listed in Table One and identified among the unresolved cases in Section Four, subsection Four.

## Definitions and assumptions

    The number of states is a positive integer $N$. In the state basis the continuous-time generator is a real matrix $L\in\mathbb R^{N\times N}$ with
    
    $$
    L_{ij}\geq 0\quad(i\ne j),\qquad \sum_{i=1}^N L_{ij}=0\quad(1\leq j\leq N).
    $$
    
    Require that for every complex unitary matrix $U$ of size $N$, if $UL=LU$ after viewing $L$ as a complex matrix, then $U=zI_N$ for some $z\in\mathbb C$.
    
    Set $A=L-\frac{\operatorname{tr}(L)}{N}I_N$, where $I_N$ is the identity. The class requires real invertible matrices $R_{+}$ and $R_{-}$ and the derived real invertible matrix $S$ satisfying
    
    $$
    SAS^{-1}=-A,\qquad R_{+}A^{\mathsf T}R_{+}^{-1}=A,\qquad R_{-}A^{\mathsf T}R_{-}^{-1}=-A,
    $$
    
    $$
    R_{+}R_{+}^{-\mathsf T}=-I_N,\qquad R_{-}R_{-}^{-\mathsf T}=I_N,\qquad S^2=I_N,\qquad S=R_{+}R_{-}^{-\mathsf T}.
    $$
    
    Here $R^{-\mathsf T}=(R^{\mathsf T})^{-1}$. The displayed conditions imply the sign relation $R_{+}R_{-}^{-\mathsf T}=-R_{-}R_{+}^{-\mathsf T}$.
