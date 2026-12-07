import { INSTANCES } from '../data/instances'

export const GITHUB_URL = 'https://github.com/sunblaze-ucb/vero'

export const PAPER_URL = 'https://arxiv.org/abs/2608.13522'

/** Author list for the head and citation. `eq` marks equal contribution (*);
    `url` links the name to a personal homepage when known. */
export type Author = { name: string; eq?: boolean; url?: string }
export const AUTHORS: Author[] = [
  { name: 'Zhe Ye', eq: true, url: 'https://zhe.sh' },
  { name: 'Hantao Lou', eq: true, url: 'https://htlou.github.io/' },
  { name: 'Yuechun Sun', eq: true, url: 'https://etha-sun.github.io/' },
  { name: 'Peiyang Song', url: 'https://peiyang-song.github.io/' },
  { name: 'Zhengxu Yan', url: 'https://zhengxuyan.github.io/' },
  { name: 'Timothe Kasriel' },
  { name: 'Qingyang Zhang' },
  { name: 'Kaiyu Yang', url: 'https://yangky11.github.io/' },
  { name: 'Soonho Kong', url: 'https://soonhokong.github.io/' },
  { name: 'Jingxuan He', url: 'https://jxhe.info/' },
  { name: 'Dawn Song', url: 'https://dawnsong.io/' },
]

export const STATS = [
  { value: String(INSTANCES.length), label: 'benchmark instances' },
  { value: INSTANCES.reduce((n, i) => n + i.apis, 0).toLocaleString('en-US'), label: 'API obligations' },
  { value: INSTANCES.reduce((n, i) => n + i.specs, 0).toLocaleString('en-US'), label: 'spec obligations' },
  { value: '4', label: 'source languages' },
  { value: '2', label: 'evaluation modes' },
] as const
