"""Independent t154 specification (Darst–Reichman–Biroli §II), NOT CPU exports.

Sites are x-fastest. Sparse inputs list sites occupied by tags 1,...,P in order.
This program imports no simulator code and evaluates the WHOLE packing.
"""
from random import Random


def export(side):
    rng = Random(0x424D5F534D414C4C + side)
    volume = side**3
    p = 10 if side == 3 else 20
    species = [0] + [1]*(p//10) + [2]*(p//2) + [3]*(4*p//10)
    near = []
    for i in range(volume):
        xyz = [i % side, i//side % side, i//(side*side)]
        nn = []
        for axis in range(3):
            for sign in (-1, 1):
                coord = xyz.copy()
                coord[axis] = (coord[axis] + sign) % side
                x, y, z = coord
                nn.append(x + side*(y + side*z))
        near.append(nn)

    def violations(row):
        return sum(sum(row[j] != 0 for j in near[i]) > species[tag]
                   for i, tag in enumerate(row) if tag)

    for case in range(128):
        # Construct independent legal inputs (not an equilibrium sample).
        while True:
            row = [0]*volume
            for tag in range(1, p+1):
                pool = [i for i in range(volume) if not row[i]]
                rng.shuffle(pool)
                for i in pool:
                    row[i] = tag
                    if not violations(row):
                        break
                    row[i] = 0
                else:
                    break
            else:
                break
        move = case % 2
        for trial in range(100000):
            a = rng.randrange(volume)
            b = rng.choice(near[a]) if move else rng.randrange(volume)
            t, u = species[row[a]], species[row[b]]
            eligible = t != 0 if move else t != u
            row[a], row[b] = row[b], row[a]
            bad = violations(row)
            row[a], row[b] = row[b], row[a]
            verdict = int(not bad and not (move and u)) if eligible else -1
            # Explicitly exercise all three clock branches and illegal packings.
            target = (-1, 0, 1)[case//2 % 3]
            if target == verdict and (target != 0 or bad):
                break
        else:
            raise ValueError(f"missing proposal at side {side}, case {case}")
        sites = ','.join(str(row.index(t)) for t in range(1, p+1))
        types = ''.join(map(str, species[1:]))
        print(side, case, move, a, b, sites, types, bad, verdict, sep='\t')


if __name__ == '__main__':
    for L in (3, 4):
        export(L)
