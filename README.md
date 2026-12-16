# Matchings in bipartite graphs with a degree cap

## Original statement

Let each side have $b$ vertices and let the maximum degree be at most a positive integer $q$. With $a=\lceil(bq-|E|)/q\rceil$, there are at least $(q/e)^b\exp(-a(1+\log q))$ matchings leaving at most $a$ uncovered vertices on each side.

## Source or original work

Guo, Kuang and Wang give the proof in the cited edition.

## Definitions and assumptions

Use a finite simple bipartite graph. A matching is a set of edges with no common endpoints.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

On some problems of subcube partitions

https://arxiv.org/pdf/2612.06977v1

File SHA-256: 7910b2d62731cc1805027b4c153c29045c5f75af0f08e5a6210fd5f400b5b1cb

p. 7, Lemma 2.2

Lemma 2.2 . Let H be a bipartite graph with b vertices in each part and maximum degree at most q , where q\geq 1 is an integer. Set L=bq-|E(H)| and a=\lceil L/q\rceil . Then H contains at least \left(\frac{q}{e}\right)^{b}\exp\bigl(-a(1+\log q)\bigr) (2.1) matchings that leave at most a vertices uncovered in each part.
